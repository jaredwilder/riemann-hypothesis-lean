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

namespace RB_T120_c39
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

theorem pt0 : ((3706336517/5000000000) ≤ Real.cos (1507/2048) ∧ Real.cos (1507/2048) ≤ (1482534607/2000000000)) ∧ ((6712099409/10000000000) ≤ Real.sin (1507/2048) ∧ Real.sin (1507/2048) ≤ (671209941/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1966841619/5000000000) ≤ Real.cos (2389/2048) ∧ Real.cos (2389/2048) ≤ (3933683239/10000000000)) ∧ ((4596904833/5000000000) ≤ Real.sin (2389/2048) ∧ Real.sin (2389/2048) ≤ (9193809667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((494772151/5000000000) ≤ Real.cos (1507/1024) ∧ Real.cos (1507/1024) ≤ (989544303/10000000000)) ∧ ((9950919659/10000000000) ≤ Real.sin (1507/1024) ∧ Real.sin (1507/1024) ≤ (497545983/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-137748663/1000000000) ≤ Real.cos (875/512) ∧ Real.cos (875/512) ≤ (-1377486629/10000000000)) ∧ ((9904672159/10000000000) ≤ Real.sin (875/512) ∧ Real.sin (875/512) ≤ (61904201/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1627532839/5000000000) ≤ Real.cos (487/256) ∧ Real.cos (487/256) ≤ (-3255065677/10000000000)) ∧ ((9455397793/10000000000) ≤ Real.sin (487/256) ∧ Real.sin (487/256) ≤ (4727698897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4751386889/10000000000) ≤ Real.cos (4231/2048) ∧ Real.cos (4231/2048) ≤ (-593923361/1250000000)) ∧ ((1759821839/2000000000) ≤ Real.sin (4231/2048) ∧ Real.sin (4231/2048) ≤ (2199777299/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-594956467/1000000000) ≤ Real.cos (2261/1024) ∧ Real.cos (2261/1024) ≤ (-5949564669/10000000000)) ∧ ((2009394813/2500000000) ≤ Real.sin (2261/1024) ∧ Real.sin (2261/1024) ≤ (8037579253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-6905227237/10000000000) ≤ Real.cos (2389/1024) ∧ Real.cos (2389/1024) ≤ (-1726306809/2500000000)) ∧ ((1446621399/2000000000) ≤ Real.sin (2389/1024) ∧ Real.sin (2389/1024) ≤ (1808276749/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-1533840043/2000000000) ≤ Real.cos (5007/2048) ∧ Real.cos (5007/2048) ≤ (-3834600107/5000000000)) ∧ ((6417426903/10000000000) ≤ Real.sin (5007/2048) ∧ Real.sin (5007/2048) ≤ (802178363/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2069397963/2500000000) ≤ Real.cos (2607/1024) ∧ Real.cos (2607/1024) ≤ (-8277591851/10000000000)) ∧ ((2805417667/5000000000) ≤ Real.sin (2607/1024) ∧ Real.sin (2607/1024) ≤ (1122167067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8759430753/10000000000) ≤ Real.cos (5403/2048) ∧ Real.cos (5403/2048) ≤ (-273732211/312500000)) ∧ ((301509049/625000000) ≤ Real.sin (5403/2048) ∧ Real.sin (5403/2048) ≤ (964828957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9137206349/10000000000) ≤ Real.cos (5577/2048) ∧ Real.cos (5577/2048) ≤ (-2284301587/2500000000)) ∧ ((2031714801/5000000000) ≤ Real.sin (5577/2048) ∧ Real.sin (5577/2048) ≤ (4063429603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((7389688033/10000000000) ≤ Real.cos (757/1024) ∧ Real.cos (757/1024) ≤ (3694844017/5000000000)) ∧ ((3368698219/5000000000) ≤ Real.sin (757/1024) ∧ Real.sin (757/1024) ≤ (6737396439/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((1944372437/5000000000) ≤ Real.cos (2399/2048) ∧ Real.cos (2399/2048) ≤ (31109959/80000000)) ∧ ((9212907429/10000000000) ≤ Real.sin (2399/2048) ∧ Real.sin (2399/2048) ≤ (921290743/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((460748923/5000000000) ≤ Real.cos (757/512) ∧ Real.cos (757/512) ≤ (921497847/10000000000)) ∧ ((9957451567/10000000000) ≤ Real.sin (757/512) ∧ Real.sin (757/512) ≤ (622340723/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-72499651/500000000) ≤ Real.cos (3515/2048) ∧ Real.cos (3515/2048) ≤ (-1449993019/10000000000)) ∧ ((9894317573/10000000000) ≤ Real.sin (3515/2048) ∧ Real.sin (3515/2048) ≤ (4947158787/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-208339989/625000000) ≤ Real.cos (3913/2048) ∧ Real.cos (3913/2048) ≤ (-3333439823/10000000000)) ∧ ((1885610553/2000000000) ≤ Real.sin (3913/2048) ∧ Real.sin (3913/2048) ≤ (4714026383/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-4832813607/10000000000) ≤ Real.cos (2125/1024) ∧ Real.cos (2125/1024) ≤ (-2416406803/5000000000)) ∧ ((1750930183/2000000000) ≤ Real.sin (2125/1024) ∧ Real.sin (2125/1024) ≤ (2188662729/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-94183933/156250000) ≤ Real.cos (2271/1024) ∧ Real.cos (2271/1024) ≤ (-6027771711/10000000000)) ∧ ((79790957/100000000) ≤ Real.sin (2271/1024) ∧ Real.sin (2271/1024) ≤ (7979095701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-279161221/400000000) ≤ Real.cos (4799/2048) ∧ Real.cos (4799/2048) ≤ (-1744757631/2500000000)) ∧ ((7161922433/10000000000) ≤ Real.sin (4799/2048) ∧ Real.sin (4799/2048) ≤ (3580961217/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-1547538721/2000000000) ≤ Real.cos (5029/2048) ∧ Real.cos (5029/2048) ≤ (-1934423401/2500000000)) ∧ ((6334674237/10000000000) ≤ Real.sin (5029/2048) ∧ Real.sin (5029/2048) ≤ (3167337119/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-2085020211/2500000000) ≤ Real.cos (5237/2048) ∧ Real.cos (5237/2048) ≤ (-8340080843/10000000000)) ∧ ((2758761113/5000000000) ≤ Real.sin (5237/2048) ∧ Real.sin (5237/2048) ≤ (5517522227/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-176307219/200000000) ≤ Real.cos (5427/2048) ∧ Real.cos (5427/2048) ≤ (-8815360949/10000000000)) ∧ ((472116631/1000000000) ≤ Real.sin (5427/2048) ∧ Real.sin (5427/2048) ≤ (4721166311/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-9186126763/10000000000) ≤ Real.cos (2801/1024) ∧ Real.cos (2801/1024) ≤ (-4593063381/5000000000)) ∧ ((493948933/1250000000) ≤ Real.sin (2801/1024) ∧ Real.sin (2801/1024) ≤ (790318293/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-9428097311/10000000000) ≤ Real.cos (2869/1024) ∧ Real.cos (2869/1024) ≤ (-942809731/1000000000)) ∧ ((416664229/1250000000) ≤ Real.sin (2869/1024) ∧ Real.sin (2869/1024) ≤ (3333313833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-9469653877/10000000000) ≤ Real.cos (1441/512) ∧ Real.cos (1441/512) ≤ (-2367413469/2500000000)) ∧ ((3213355793/10000000000) ≤ Real.sin (1441/512) ∧ Real.sin (1441/512) ≤ (1606677897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-9679408481/10000000000) ≤ Real.cos (2957/1024) ∧ Real.cos (2957/1024) ≤ (-60496303/62500000)) ∧ ((2511782529/10000000000) ≤ Real.sin (2957/1024) ∧ Real.sin (2957/1024) ≤ (251178253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-9829271101/10000000000) ≤ Real.cos (6055/2048) ∧ Real.cos (6055/2048) ≤ (-98292711/100000000)) ∧ ((1839953703/10000000000) ≤ Real.sin (6055/2048) ∧ Real.sin (6055/2048) ≤ (229994213/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (339/320) ≤ t) (h4 : t ≤ (681/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (339/320) ≤ t ∧ t ≤ (681/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (192447/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (193345/262144) := imul_nn (192447/262144) (193345/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1507/2048) (449/262144) (by norm_num) hx2
  have hc2 : (3700582841/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7424169513/10000000000) := cos_encl2 _ (1507/2048) (isub (3700582841/5000000000) (7424169513/10000000000) (imul_nn (92658277/125000000) (1482534607/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5748239/5000000000) (5748239/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6699393143/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (672479583/1000000000) := sin_encl2 _ (1507/2048) (iadd (6699393143/10000000000) (672479583/1000000000) (imul_nn (6712089563/10000000000) (671209941/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-634821/500000000) (634821/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2609631229/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2624840923/5000000000) := imul_nn (2609631229/5000000000) (2624840923/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (590547027/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (951029971/2000000000) := imul_nn (590547027/1250000000) (951029971/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7609631229/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7624840923/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (590547027/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (951029971/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1220377/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1225959/1048576) := imul_nn (1220377/1048576) (1225959/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2389/2048) (2791/1048576) (by norm_num) hx3
  have hc3 : (3909198093/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3958154449/10000000000) := cos_encl2 _ (2389/2048) (isub (3909198093/10000000000) (3958154449/10000000000) (imul_nn (3933669303/10000000000) (3933683239/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2447121/1000000000) (2447121/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9183306793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2301069993/2500000000) := sin_encl2 _ (2389/2048) (iadd (9183306793/10000000000) (2301069993/2500000000) (imul_nn (4596888549/5000000000) (9193809667/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2094061/2000000000) (2094061/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (28091387/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (571310551/2500000000) := imul_nn (28091387/125000000) (571310551/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1055855729/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5314095071/10000000000) := imul_nn (1055855729/2000000000) (5314095071/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8733286709/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (350698481/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10003654861/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5034622463/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1539577/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1546759/1048576) := imul_nn (1539577/1048576) (1546759/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1507/1024) (3591/1048576) (by norm_num) hx4
  have hc4 : (955460137/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (204724533/2000000000) := cos_encl2 _ (1507/1024) (isub (955460137/10000000000) (204724533/2000000000) (imul_nn (989538499/10000000000) (989544303/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-17039181/5000000000) (17039181/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9947472467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4977154249/5000000000) := sin_encl2 _ (1507/1024) (iadd (9947472467/10000000000) (4977154249/5000000000) (imul_nn (1990172261/2000000000) (497545983/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1694419/5000000000) (1694419/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (237574949/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (102362291/2000000000) := imul_nn (237574949/5000000000) (102362291/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4946873601/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1244288859/2500000000) := imul_nn (4946873601/10000000000) (1244288859/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (4485430829/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3609347101/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7475264231/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7523200181/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (446955/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (449045/262144) := imul_nn (446955/262144) (449045/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (875/512) (1045/262144) (by norm_num) hx5
  have hc5 : (-708485103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-334498027/2500000000) := cos_encl2 _ (875/512) (isub (-708485103/5000000000) (-334498027/2500000000) (imul_py (-137748663/1000000000) (-344368921/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4935447/1250000000) (4935447/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1979820461/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2477540829/2500000000) := sin_encl2 _ (875/512) (iadd (1979820461/2000000000) (2477540829/2500000000) (imul_nn (9904593461/10000000000) (61904201/62500000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1372789/2500000000) (1372789/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-633688587/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4645453/78125000) := imul_px (-633688587/10000000000) (-4645453/78125000) hp5 hc5 (by norm_num)
  have hi5 : (4399266803/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (276997593/625000000) := imul_nn (4399266803/10000000000) (276997593/625000000) hp5 hs5 (by norm_num)
  have hS5 : (17308034729/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17452117521/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3869959053/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (389567237/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1990347/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1999157/1048576) := imul_nn (1990347/1048576) (1999157/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (487/256) (4405/1048576) (by norm_num) hx6
  have hc6 : (-3294787193/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3215315439/10000000000) := cos_encl2 _ (487/256) (isub (-3294787193/10000000000) (-3215315439/10000000000) (imul_py (-1627532839/5000000000) (-1627518477/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7944303/2000000000) (7944303/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4720820019/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1893814423/2000000000) := sin_encl2 _ (487/256) (iadd (4720820019/5000000000) (1893814423/2000000000) (imul_nn (9455314359/10000000000) (4727698897/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-13674321/10000000000) (13674321/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1345091681/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-13034913/100000000) := imul_px (-1345091681/10000000000) (-13034913/100000000) hp6 hc6 (by norm_num)
  have hi6 : (3827647981/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3865733773/10000000000) := imul_nn (3827647981/10000000000) (3865733773/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1995367881/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16148626221/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11588721623/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23344095623/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2161393/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2171151/1048576) := imul_nn (2161393/1048576) (2171151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4231/2048) (4879/1048576) (by norm_num) hx7
  have hc7 : (-2396164471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-23551967/50000000) := cos_encl2 _ (4231/2048) (isub (-2396164471/5000000000) (-23551967/50000000) (imul_py (-4751386889/10000000000) (-4751335453/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-40942053/10000000000) (40942053/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8776905849/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (882121729/1000000000) := sin_encl2 _ (4231/2048) (iadd (8776905849/10000000000) (882121729/1000000000) (imul_nn (8799013943/10000000000) (2199777299/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-11054047/5000000000) (11054047/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-113208173/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-176687903/1000000000) := imul_px (-113208173/625000000) (-176687903/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (658447377/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (666821601/2000000000) := imul_nn (658447377/2000000000) (666821601/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (353790307/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14381747191/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26469680131/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6669550907/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (577479/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (580153/262144) := imul_nn (577479/262144) (580153/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2261/1024) (1337/262144) (by norm_num) hx8
  have hc8 : (-46801237/78125000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5908493621/10000000000) := cos_encl2 _ (2261/1024) (isub (-46801237/78125000) (-5908493621/10000000000) (imul_py (-594956467/1000000000) (-5949487287/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20496833/5000000000) (20496833/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (2001782611/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4033961761/5000000000) := sin_encl2 _ (2261/1024) (iadd (2001782611/2500000000) (4033961761/5000000000) (imul_nn (8037474713/10000000000) (8037579253/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-30344269/10000000000) (30344269/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-529495767/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2072067631/10000000000) := imul_px (-529495767/2500000000) (-2072067631/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2808044973/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (285244287/1000000000) := imul_nn (2808044973/10000000000) (285244287/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (3008407303/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (307741989/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1829857819/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14765323249/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1220377/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1225959/524288) := imul_nn (1220377/524288) (1225959/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2389/1024) (2791/524288) (by norm_num) hx9
  have hc9 : (-108495813/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3433312299/5000000000) := cos_encl2 _ (2389/1024) (isub (-108495813/156250000) (-3433312299/5000000000) (imul_py (-6905227237/10000000000) (-6905129393/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-7700959/2000000000) (7700959/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (143924903/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (454366647/625000000) := sin_encl2 _ (2389/1024) (iadd (143924903/200000000) (454366647/625000000) (imul_nn (3616502253/5000000000) (1808276749/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-9189839/2500000000) (9189839/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-144661153/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-567328163/2500000000) := imul_px (-144661153/625000000) (-567328163/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (2378247119/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (121164497/500000000) := imul_nn (2378247119/10000000000) (121164497/500000000) hp9 hs9 (by norm_num)
  have hS9 : (2429762691/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2510091727/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31655972223/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15976968219/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (79931/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (80293/32768) := imul_nn (79931/32768) (80293/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5007/2048) (181/32768) (by norm_num) hx10
  have hc10 : (-7704648039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-119275553/156250000) := cos_encl2 _ (5007/2048) (isub (-7704648039/10000000000) (-119275553/156250000) (imul_py (-1533840043/2000000000) (-479317701/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2215489/625000000) (2215489/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (318748339/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (51678313/80000000) := sin_encl2 _ (5007/2048) (iadd (318748339/500000000) (51678313/80000000) (imul_nn (6417329001/10000000000) (802178363/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-42362221/10000000000) (42362221/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-243642477/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2392351531/10000000000) := imul_px (-243642477/1000000000) (-2392351531/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (998944851/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2042765633/10000000000) := imul_nn (998944851/5000000000) (2042765633/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3641312997/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7648015377/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1346154477/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33996702071/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1331833/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1337735/524288) := imul_nn (1331833/524288) (1337735/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2607/1024) (2951/524288) (by norm_num) hx11
  have hc11 : (-8309172921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-412293983/500000000) := cos_encl2 _ (2607/1024) (isub (-8309172921/10000000000) (-412293983/500000000) (imul_py (-2069397963/2500000000) (-8277460729/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-31581069/10000000000) (31581069/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2782077659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (707178309/1250000000) := sin_encl2 _ (2607/1024) (iadd (2782077659/5000000000) (707178309/1250000000) (imul_nn (1122149291/2000000000) (1122167067/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-46591137/10000000000) (46591137/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2505310913/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1231523007/5000000000) := imul_px (-2505310913/10000000000) (-1231523007/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1662014381/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1705778953/10000000000) := imul_nn (1662014381/10000000000) (1705778953/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4777315081/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5184969363/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17657938153/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (278925633/78125000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (345017/131072) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (346567/131072) := imul_nn (345017/131072) (346567/131072) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5403/2048) (775/131072) (by norm_num) hx12
  have hc12 : (-549247179/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8730753521/10000000000) := cos_encl2 _ (5403/2048) (isub (-549247179/625000000) (-8730753521/10000000000) (imul_py (-8759430753/10000000000) (-136863713/156250000) pt30.1 hd12.1 (by norm_num)) (imul_px (-28524111/10000000000) (28524111/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4772267861/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4875937379/10000000000) := sin_encl2 _ (5403/2048) (iadd (4772267861/10000000000) (4875937379/10000000000) (imul_nn (964812091/2000000000) (964828957/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-25896297/5000000000) (25896297/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-126843279/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1248002137/5000000000) := imul_px (-126843279/500000000) (-1248002137/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (272865359/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (703781363/5000000000) := imul_nn (272865359/2000000000) (703781363/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (2240449501/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2688965089/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36680203101/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5937607/1600000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (712251/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (715461/262144) := imul_nn (712251/262144) (715461/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5577/2048) (1605/262144) (by norm_num) hx13
  have hc13 : (-9162085059/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4556078189/5000000000) := cos_encl2 _ (5577/2048) (isub (-9162085059/10000000000) (-4556078189/5000000000) (imul_py (-9137206349/10000000000) (-571064693/625000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-2487871/1000000000) (2487871/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (4007410079/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1029843241/2500000000) := sin_encl2 _ (5577/2048) (iadd (4007410079/10000000000) (1029843241/2500000000) (imul_nn (25395959/62500000) (4063429603/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-55943361/10000000000) (55943361/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1270553277/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1251030497/5000000000) := imul_px (-1270553277/5000000000) (-1251030497/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (275093623/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1142509109/10000000000) := imul_nn (275093623/2500000000) (1142509109/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-300657053/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (37380819/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37780577593/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38252552859/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-5840753/625000000) (150328527/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (40023799387/10000000000) (40703107027/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-16517192601/5000000000) (-16263396461/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6895962137/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1040830329/1250000000) := iadd (6895962137/10000000000) (1040830329/1250000000) (iadd (39930347339/10000000000) (20426717777/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-39989737/1250000000) (198877639/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1912627643/1000000000) (-3748541683/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (3576217099/2500000000) (14852618417/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1785086051/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5020285673/10000000000) := isub (1785086051/5000000000) (5020285673/10000000000) (isub (18422790519/10000000000) (19325154069/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6895962137/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1785086051/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (1/2) (129/256) (681/640) (4653165/16777216) (6895962137/10000000000) (1785086051/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (339/320) ≤ t) (h4 : t ≤ (681/640)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (339/320) ≤ t ∧ t ≤ (681/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2 : (192447/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (193345/262144) := imul_nn (192447/262144) (193345/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1507/2048) (449/262144) (by norm_num) hx2
  have hc2 : (3700582841/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7424169513/10000000000) := cos_encl2 _ (1507/2048) (isub (3700582841/5000000000) (7424169513/10000000000) (imul_nn (92658277/125000000) (1482534607/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5748239/5000000000) (5748239/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6699393143/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (672479583/1000000000) := sin_encl2 _ (1507/2048) (iadd (6699393143/10000000000) (672479583/1000000000) (imul_nn (6712089563/10000000000) (671209941/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-634821/500000000) (634821/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (208205993/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (104709737/200000000) := imul_nn (208205993/400000000) (104709737/200000000) hp2 hc2 (by norm_num)
  have hi2 : (1177900433/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (237114603/500000000) := imul_nn (1177900433/2500000000) (237114603/500000000) hp2 hs2 (by norm_num)
  have hS2 : (608205993/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (304709737/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1177900433/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (237114603/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3 : (1220377/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1225959/1048576) := imul_nn (1220377/1048576) (1225959/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2389/2048) (2791/1048576) (by norm_num) hx3
  have hc3 : (3909198093/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3958154449/10000000000) := cos_encl2 _ (2389/2048) (isub (3909198093/10000000000) (3958154449/10000000000) (imul_nn (3933669303/10000000000) (3933683239/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2447121/1000000000) (2447121/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9183306793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2301069993/2500000000) := sin_encl2 _ (2389/2048) (iadd (9183306793/10000000000) (2301069993/2500000000) (imul_nn (4596888549/5000000000) (9193809667/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2094061/2000000000) (2094061/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (559421891/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (113772803/500000000) := imul_nn (559421891/2500000000) (113772803/500000000) hp3 hc3 (by norm_num)
  have hi3 : (525667181/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5291338403/10000000000) := imul_nn (525667181/1000000000) (5291338403/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17442837389/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1751094291/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4984136771/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10033630463/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (1539577/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1546759/1048576) := imul_nn (1539577/1048576) (1546759/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1507/1024) (3591/1048576) (by norm_num) hx4
  have hc4 : (955460137/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (204724533/2000000000) := cos_encl2 _ (1507/1024) (isub (955460137/10000000000) (204724533/2000000000) (imul_nn (989538499/10000000000) (989544303/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-17039181/5000000000) (17039181/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9947472467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4977154249/5000000000) := sin_encl2 _ (1507/1024) (iadd (9947472467/10000000000) (4977154249/5000000000) (imul_nn (1990172261/2000000000) (497545983/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1694419/5000000000) (1694419/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (472583851/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (254523699/5000000000) := imul_nn (472583851/10000000000) (254523699/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4920158011/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4950276123/10000000000) := imul_nn (4920158011/10000000000) (4950276123/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (447885531/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4504997577/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14888431553/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7491953293/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5 : (446955/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (449045/262144) := imul_nn (446955/262144) (449045/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (875/512) (1045/262144) (by norm_num) hx5
  have hc5 : (-708485103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-334498027/2500000000) := cos_encl2 _ (875/512) (isub (-708485103/5000000000) (-334498027/2500000000) (imul_py (-137748663/1000000000) (-344368921/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4935447/1250000000) (4935447/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1979820461/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2477540829/2500000000) := sin_encl2 _ (875/512) (iadd (1979820461/2000000000) (2477540829/2500000000) (imul_nn (9904593461/10000000000) (61904201/62500000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1372789/2500000000) (1372789/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-314858559/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-590891481/10000000000) := imul_px (-314858559/5000000000) (-590891481/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1092924089/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4404185389/10000000000) := imul_nn (1092924089/2500000000) (4404185389/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8642852061/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17429098827/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19260127909/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (775523679/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (1990347/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1999157/1048576) := imul_nn (1990347/1048576) (1999157/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (487/256) (4405/1048576) (by norm_num) hx6
  have hc6 : (-3294787193/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3215315439/10000000000) := cos_encl2 _ (487/256) (isub (-3294787193/10000000000) (-3215315439/10000000000) (imul_py (-1627532839/5000000000) (-1627518477/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7944303/2000000000) (7944303/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4720820019/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1893814423/2000000000) := sin_encl2 _ (487/256) (iadd (4720820019/5000000000) (1893814423/2000000000) (imul_nn (9455314359/10000000000) (4727698897/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-13674321/10000000000) (13674321/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-83481887/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-647199957/5000000000) := imul_px (-83481887/625000000) (-647199957/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1900475753/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (959692947/2500000000) := imul_nn (1900475753/5000000000) (959692947/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1594999393/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16134698913/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4612215883/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23226863763/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7 : (2161393/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2171151/1048576) := imul_nn (2161393/1048576) (2171151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4231/2048) (4879/1048576) (by norm_num) hx7
  have hc7 : (-2396164471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-23551967/50000000) := cos_encl2 _ (4231/2048) (isub (-2396164471/5000000000) (-23551967/50000000) (imul_py (-4751386889/10000000000) (-4751335453/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-40942053/10000000000) (40942053/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8776905849/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (882121729/1000000000) := sin_encl2 _ (4231/2048) (iadd (8776905849/10000000000) (882121729/1000000000) (imul_nn (8799013943/10000000000) (2199777299/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-11054047/5000000000) (11054047/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1797614663/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-175349963/1000000000) := imul_px (-1797614663/10000000000) (-175349963/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (816826741/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (661772167/2000000000) := imul_nn (816826741/2500000000) (661772167/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (14152379267/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14381199283/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26328386379/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13267862299/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp48 rp49 h1 h2
  have hx8 : (577479/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (580153/262144) := imul_nn (577479/262144) (580153/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2261/1024) (1337/262144) (by norm_num) hx8
  have hc8 : (-46801237/78125000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5908493621/10000000000) := cos_encl2 _ (2261/1024) (isub (-46801237/78125000) (-5908493621/10000000000) (imul_py (-594956467/1000000000) (-5949487287/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20496833/5000000000) (20496833/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (2001782611/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4033961761/5000000000) := sin_encl2 _ (2261/1024) (iadd (2001782611/2500000000) (4033961761/5000000000) (imul_nn (8037474713/10000000000) (8037579253/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-30344269/10000000000) (30344269/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1050424471/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2055304517/10000000000) := imul_px (-1050424471/5000000000) (-2055304517/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2785327771/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (176835443/625000000) := imul_nn (2785327771/10000000000) (176835443/625000000) hp8 hs8 (by norm_num)
  have hS8 : (482061213/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6162947383/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (582274283/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14682545843/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp50 rp51 h1 h2
  have hx9 : (1220377/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1225959/524288) := imul_nn (1220377/524288) (1225959/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2389/1024) (2791/524288) (by norm_num) hx9
  have hc9 : (-108495813/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3433312299/5000000000) := cos_encl2 _ (2389/1024) (isub (-108495813/156250000) (-3433312299/5000000000) (imul_py (-6905227237/10000000000) (-6905129393/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-7700959/2000000000) (7700959/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (143924903/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (454366647/625000000) := sin_encl2 _ (2389/1024) (iadd (143924903/200000000) (454366647/625000000) (imul_nn (3616502253/5000000000) (1808276749/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-9189839/2500000000) (9189839/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-229479753/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2249918791/10000000000) := imul_px (-229479753/1000000000) (-2249918791/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (147370143/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2402579949/10000000000) := imul_nn (147370143/625000000) (2402579949/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1951346559/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (403039039/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15735818219/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6353534327/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10 : (79931/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (80293/32768) := imul_nn (79931/32768) (80293/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5007/2048) (181/32768) (by norm_num) hx10
  have hc10 : (-7704648039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-119275553/156250000) := cos_encl2 _ (5007/2048) (isub (-7704648039/10000000000) (-119275553/156250000) (imul_py (-1533840043/2000000000) (-479317701/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2215489/625000000) (2215489/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (318748339/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (51678313/80000000) := sin_encl2 _ (5007/2048) (iadd (318748339/500000000) (51678313/80000000) (imul_nn (6417329001/10000000000) (802178363/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-42362221/10000000000) (42362221/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-482921783/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-237092967/1000000000) := imul_px (-482921783/2000000000) (-237092967/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (79199999/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (101223731/500000000) := imul_nn (79199999/400000000) (101223731/500000000) hp10 hs10 (by norm_num)
  have hS10 : (183553097/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1541009261/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33451636413/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6758429251/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp54 rp55 h1 h2
  have hx11 : (1331833/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1337735/524288) := imul_nn (1331833/524288) (1337735/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2607/1024) (2951/524288) (by norm_num) hx11
  have hc11 : (-8309172921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-412293983/500000000) := cos_encl2 _ (2607/1024) (isub (-8309172921/10000000000) (-412293983/500000000) (imul_py (-2069397963/2500000000) (-8277460729/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-31581069/10000000000) (31581069/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2782077659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (707178309/1250000000) := sin_encl2 _ (2607/1024) (iadd (2782077659/5000000000) (707178309/1250000000) (imul_nn (1122149291/2000000000) (1122167067/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-46591137/10000000000) (46591137/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1240977101/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2440082491/10000000000) := imul_px (-1240977101/5000000000) (-2440082491/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1646519053/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1689876181/10000000000) := imul_nn (1646519053/10000000000) (1689876181/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2430084839/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2632481907/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17549077733/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8870505609/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2611915643/10000000000) (-2392114763/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (18591054223/5000000000) (37755089499/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-13650748111/5000000000) (-26840907401/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7268696581/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (1704413467/2000000000) := iadd (7268696581/10000000000) (1704413467/2000000000) (iadd (34570192803/10000000000) (2210185921/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1287185563/2500000000) (5602250559/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-550075299/312500000) (-17274873393/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (18111709583/10000000000) (18588637991/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1917488827/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (318309409/625000000) := isub (1917488827/5000000000) (318309409/625000000) (isub (4484723129/2000000000) (23204660127/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7268696581/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1917488827/5000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (129/256) (65/128) (681/640) (5011363/16777216) (7268696581/10000000000) (1917488827/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (681/640) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (681/640) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (773379/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (776957/1048576) := imul_nn (773379/1048576) (776957/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (757/1024) (1789/1048576) (by norm_num) hx2
  have hc2 : (7378182447/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (462573929/625000000) := cos_encl2 _ (757/1024) (isub (7378182447/10000000000) (462573929/625000000) (imul_nn (7389677277/10000000000) (3694844017/5000000000) pt56.1 hd2.1 (by norm_num)) (imul_px (-1149483/1000000000) (1149483/1000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (210149341/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6750004159/10000000000) := sin_encl2 _ (757/1024) (iadd (210149341/312500000) (6750004159/10000000000) (imul_nn (842173329/1250000000) (6737396439/10000000000) pt56.2 hd2.1 (by norm_num)) (imul_px (-315193/250000000) (315193/250000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5203054803/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2616713913/5000000000) := imul_nn (5203054803/10000000000) (2616713913/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1517529/3200000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (119324371/250000000) := imul_nn (1517529/3200000) (119324371/250000000) hp2 hs2 (by norm_num)
  have hS2 : (15203054803/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7616713913/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1517529/3200000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (119324371/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1225399/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231177/1048576) := imul_nn (1225399/1048576) (1231177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2399/2048) (2889/1048576) (by norm_num) hx3
  have hc3 : (482918379/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3914127957/10000000000) := cos_encl2 _ (2399/2048) (isub (482918379/1250000000) (3914127957/10000000000) (imul_nn (1944365057/5000000000) (31109959/80000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-12691541/5000000000) (12691541/5000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4601079163/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1844724313/2000000000) := sin_encl2 _ (2399/2048) (iadd (4601079163/5000000000) (1844724313/2000000000) (imul_nn (9212872461/10000000000) (921290743/1000000000) pt57.2 hd3.1 (by norm_num)) (imul_px (-2142827/2000000000) (2142827/2000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1110476103/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2259823489/10000000000) := imul_nn (1110476103/5000000000) (2259823489/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5290115971/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1331315487/2500000000) := imul_nn (5290115971/10000000000) (1331315487/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (17424007009/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3498650263/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (627024631/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2524559197/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (773379/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (776957/524288) := imul_nn (773379/524288) (776957/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (757/512) (1789/524288) (by norm_num) hx4
  have hc4 : (887515199/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (955475129/10000000000) := cos_encl2 _ (757/512) (isub (887515199/10000000000) (955475129/10000000000) (imul_nn (921492481/10000000000) (921497847/10000000000) pt58.1 hd4.1 (by norm_num)) (imul_px (-16988641/5000000000) (16988641/5000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9954249219/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4980297973/5000000000) := sin_encl2 _ (757/512) (iadd (9954249219/10000000000) (4980297973/5000000000) (imul_nn (9957393597/10000000000) (622340723/625000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-1572189/5000000000) (1572189/5000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (44136091/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (477737679/10000000000) := imul_nn (44136091/1000000000) (477737679/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1237560919/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4980299161/10000000000) := imul_nn (1237560919/2500000000) (4980299161/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17865367919/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8985494497/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3745659443/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15078535949/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (897859/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901821/524288) := imul_nn (897859/524288) (901821/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3515/2048) (1981/524288) (by norm_num) hx5
  have hc5 : (-37184457/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-44143669/312500000) := cos_encl2 _ (3515/2048) (isub (-37184457/250000000) (-44143669/312500000) (imul_py (-72499651/500000000) (-362495667/2500000000) pt59.1 hd5.1 (by norm_num)) (imul_px (-1869263/500000000) (1869263/500000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1977753641/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1237474539/1250000000) := sin_encl2 _ (3515/2048) (iadd (1977753641/2000000000) (1237474539/1250000000) (imul_nn (9894246943/10000000000) (4947158787/5000000000) pt59.2 hd5.1 (by norm_num)) (imul_nx (-2739369/5000000000) (2739369/5000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-665176047/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-627773377/10000000000) := imul_px (-665176047/10000000000) (-627773377/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4394674219/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4427325221/10000000000) := imul_nn (4394674219/10000000000) (4427325221/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (134376499/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17343215617/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19377311991/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1950586117/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (499737/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (501991/262144) := imul_nn (499737/262144) (501991/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3913/2048) (1127/262144) (by norm_num) hx6
  have hc6 : (-421746571/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3292876273/10000000000) := cos_encl2 _ (3913/2048) (isub (-421746571/1250000000) (-3292876273/10000000000) (imul_py (-208339989/625000000) (-3333409017/10000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-5066593/1250000000) (5066593/1250000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1176704329/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (944238377/1000000000) := sin_encl2 _ (3913/2048) (iadd (1176704329/1250000000) (944238377/1000000000) (imul_nn (2356991409/2500000000) (4714026383/5000000000) pt60.2 hd6.1 (by norm_num)) (imul_nx (-3582751/2500000000) (3582751/2500000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-688709493/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-33373363/250000000) := imul_px (-688709493/5000000000) (-33373363/250000000) hp6 hc6 (by norm_num)
  have hi6 : (477036821/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1927419149/5000000000) := imul_nn (477036821/1250000000) (1927419149/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7911386443/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16008281097/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23193606559/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5840174867/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1085575/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1090425/524288) := imul_nn (1085575/524288) (1090425/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2125/1024) (2425/524288) (by norm_num) hx7
  have hc7 : (-4873306673/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1198067211/2500000000) := cos_encl2 _ (2125/1024) (isub (-4873306673/10000000000) (-1198067211/2500000000) (imul_py (-4832813607/10000000000) (-483276191/1000000000) pt61.1 hd7.1 (by norm_num)) (imul_px (-20246533/5000000000) (20246533/5000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2183050989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2194251057/2500000000) := sin_encl2 _ (2125/1024) (iadd (2183050989/2500000000) (2194251057/2500000000) (imul_nn (2188639317/2500000000) (2188662729/2500000000) pt61.2 hd7.1 (by norm_num)) (imul_nx (-698541/312500000) (698541/312500000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-368387497/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1797590691/10000000000) := imul_px (-368387497/2000000000) (-1797590691/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1637734553/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (414674629/1250000000) := imul_nn (1637734553/5000000000) (414674629/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (13980835401/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7105345203/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5293815133/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (53356193/20000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2320137/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2330871/1048576) := imul_nn (2320137/1048576) (2330871/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2271/1024) (5367/1048576) (by norm_num) hx8
  have hc8 : (-6068611677/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5986852789/10000000000) := cos_encl2 _ (2271/1024) (isub (-6068611677/10000000000) (-5986852789/10000000000) (imul_py (-94183933/156250000) (-3013846377/5000000000) pt62.1 hd8.1 (by norm_num)) (imul_px (-8167993/2000000000) (8167993/2000000000) pt62.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1589627763/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2002487017/2500000000) := sin_encl2 _ (2271/1024) (iadd (1589627763/2000000000) (2002487017/2500000000) (imul_nn (3989495591/5000000000) (7979095701/10000000000) pt62.2 hd8.1 (by norm_num)) (imul_nx (-30852367/10000000000) (30852367/10000000000) pt62.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2145579103/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1049773823/5000000000) := imul_px (-2145579103/10000000000) (-1049773823/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2787357019/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (707986361/2500000000) := imul_nn (2787357019/10000000000) (707986361/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (5917628149/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (302778569/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7314108171/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3688755243/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1225777/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1231311/524288) := imul_nn (1225777/524288) (1231311/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4799/2048) (2767/524288) (by norm_num) hx9
  have hc9 : (-438551783/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3470567663/5000000000) := cos_encl2 _ (4799/2048) (isub (-438551783/625000000) (-3470567663/5000000000) (imul_py (-279161221/400000000) (-6978933329/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_px (-37798003/10000000000) (37798003/10000000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7124989923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7198755201/10000000000) := sin_encl2 _ (4799/2048) (iadd (7124989923/10000000000) (7198755201/10000000000) (imul_nn (716182269/1000000000) (3580961217/5000000000) pt63.2 hd9.1 (by norm_num)) (imul_nx (-36832767/10000000000) (36832767/10000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1169471979/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2293937289/10000000000) := imul_px (-1169471979/5000000000) (-2293937289/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1177349187/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (599896553/2500000000) := imul_nn (1177349187/5000000000) (599896553/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (474815617/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9817205471/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15805565529/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7977407039/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1284555/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1290293/524288) := imul_nn (1284555/524288) (1290293/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5029/2048) (2869/524288) (by norm_num) hx10
  have hc10 : (-971544763/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7702913253/10000000000) := cos_encl2 _ (5029/2048) (isub (-971544763/1250000000) (-7702913253/10000000000) (imul_py (-1547538721/2000000000) (-967197219/1250000000) pt64.1 hd10.1 (by norm_num)) (imul_px (-34664499/10000000000) (34664499/10000000000) pt64.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6292237313/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1594254079/2500000000) := sin_encl2 _ (5029/2048) (iadd (6292237313/10000000000) (1594254079/2500000000) (imul_nn (6334579391/10000000000) (3167337119/5000000000) pt64.2 hd10.1 (by norm_num)) (imul_nx (-21171039/5000000000) (21171039/5000000000) pt64.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1228918291/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2414062943/10000000000) := imul_px (-1228918291/5000000000) (-2414062943/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (197196261/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2016590561/10000000000) := imul_nn (197196261/1000000000) (2016590561/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3519237879/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (57837051/78125000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8395773417/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33926218717/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2675449/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2687239/1048576) := imul_nn (2675449/1048576) (2687239/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5237/2048) (5895/1048576) (by norm_num) hx11
  have hc11 : (-4185549929/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8308930031/10000000000) := cos_encl2 _ (5237/2048) (isub (-4185549929/5000000000) (-8308930031/10000000000) (imul_py (-2085020211/2500000000) (-1667989809/2000000000) pt65.1 hd11.1 (by norm_num)) (imul_px (-15509507/5000000000) (15509507/5000000000) pt65.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5470547847/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1391102353/2500000000) := sin_encl2 _ (5237/2048) (iadd (5470547847/10000000000) (1391102353/2500000000) (imul_nn (689679379/1250000000) (5517522227/10000000000) pt65.2 hd11.1 (by norm_num)) (imul_nx (-9377437/2000000000) (9377437/2000000000) pt65.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-504796519/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2481879173/10000000000) := imul_px (-504796519/2000000000) (-2481879173/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1634053809/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1677733243/10000000000) := imul_nn (1634053809/10000000000) (1677733243/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4514493163/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (984252671/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35217147477/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (890098799/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1386249/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1392375/524288) := imul_nn (1386249/524288) (1392375/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5427/2048) (3063/524288) (by norm_num) hx12
  have hc12 : (-884294299/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2196907117/2500000000) := cos_encl2 _ (5427/2048) (isub (-884294299/1000000000) (-2196907117/2500000000) (imul_py (-176307219/200000000) (-2203802627/2500000000) pt66.1 hd12.1 (by norm_num)) (imul_px (-689551/250000000) (689551/250000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4669584559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4772667491/10000000000) := sin_encl2 _ (5427/2048) (iadd (4669584559/10000000000) (4772667491/10000000000) (imul_nn (4721085739/10000000000) (4721166311/10000000000) pt66.2 hd12.1 (by norm_num)) (imul_nx (-2575059/500000000) (2575059/500000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1276369647/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2512264051/10000000000) := imul_px (-1276369647/5000000000) (-2512264051/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1334971029/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (68887563/500000000) := imul_nn (1334971029/10000000000) (68887563/500000000) hp12 hs12 (by norm_num)
  have hS12 : (1961753869/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (301124913/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (18276059253/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1849085161/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2861843/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2874605/1048576) := imul_nn (2861843/1048576) (2874605/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2801/1024) (6381/1048576) (by norm_num) hx13
  have hc13 : (-4605086881/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1145238709/1250000000) := cos_encl2 _ (2801/1024) (isub (-4605086881/5000000000) (-1145238709/1250000000) (imul_py (-9186126763/10000000000) (-9185956671/10000000000) pt67.1 hd13.1 (by norm_num)) (imul_px (-24046999/10000000000) (24046999/10000000000) pt67.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1947808539/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4007492683/10000000000) := sin_encl2 _ (2801/1024) (iadd (1947808539/5000000000) (4007492683/10000000000) (imul_nn (493939787/1250000000) (790318293/2000000000) pt67.2 hd13.1 (by norm_num)) (imul_nx (-27950609/5000000000) (27950609/5000000000) pt67.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2554443967/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1006289/4000000) := imul_px (-2554443967/10000000000) (-1006289/4000000) hp13 hc13 (by norm_num)
  have hi13 : (133709727/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (555739543/5000000000) := imul_nn (133709727/1250000000) (555739543/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-296345049/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-26680799/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18810898161/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (19046591153/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (5294471/1000000000) (296345049/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (5003992831/1250000000) (4071208859/1000000000) hT hI13 (by norm_num)
  have e3 := icmul (-33207771571/10000000000) (-13081757/4000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6877115787/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8304041139/10000000000) := iadd (6877115787/10000000000) (8304041139/10000000000) (iadd (20042443679/5000000000) (41008433639/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-633437543/10000000000) (-2271203/200000000) hT hS13 (by norm_num)
  have f2 := imul_py (-19046591153/10000000000) (-18663938019/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (1738226451/1250000000) (7224614059/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1790636179/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1005443879/2000000000) := isub (1790636179/5000000000) (1005443879/2000000000) (isub (4507625119/2500000000) (18933031003/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6877115787/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1790636179/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (1/2) (129/256) (171/160) (4653165/16777216) (6877115787/10000000000) (1790636179/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (681/640) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (681/640) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2 : (773379/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (776957/1048576) := imul_nn (773379/1048576) (776957/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (757/1024) (1789/1048576) (by norm_num) hx2
  have hc2 : (7378182447/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (462573929/625000000) := cos_encl2 _ (757/1024) (isub (7378182447/10000000000) (462573929/625000000) (imul_nn (7389677277/10000000000) (3694844017/5000000000) pt56.1 hd2.1 (by norm_num)) (imul_px (-1149483/1000000000) (1149483/1000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (210149341/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6750004159/10000000000) := sin_encl2 _ (757/1024) (iadd (210149341/312500000) (6750004159/10000000000) (imul_nn (842173329/1250000000) (6737396439/10000000000) pt56.2 hd2.1 (by norm_num)) (imul_px (-315193/250000000) (315193/250000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1037797199/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5219276781/10000000000) := imul_nn (1037797199/2000000000) (5219276781/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2364727617/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4760068847/10000000000) := imul_nn (2364727617/5000000000) (4760068847/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3037797199/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15219276781/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2364727617/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4760068847/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3 : (1225399/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231177/1048576) := imul_nn (1225399/1048576) (1231177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2399/2048) (2889/1048576) (by norm_num) hx3
  have hc3 : (482918379/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3914127957/10000000000) := cos_encl2 _ (2399/2048) (isub (482918379/1250000000) (3914127957/10000000000) (imul_nn (1944365057/5000000000) (31109959/80000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-12691541/5000000000) (12691541/5000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4601079163/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1844724313/2000000000) := sin_encl2 _ (2399/2048) (iadd (4601079163/5000000000) (1844724313/2000000000) (imul_nn (9212872461/10000000000) (921290743/1000000000) pt57.2 hd3.1 (by norm_num)) (imul_px (-2142827/2000000000) (2142827/2000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2211441683/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2250146197/10000000000) := imul_nn (2211441683/10000000000) (2250146197/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5267462729/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (265122873/500000000) := imul_nn (5267462729/10000000000) (265122873/500000000) hp3 hs3 (by norm_num)
  have hS3 : (8700213839/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8734711489/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9996917963/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10062526307/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (773379/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (776957/524288) := imul_nn (773379/524288) (776957/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (757/512) (1789/524288) (by norm_num) hx4
  have hc4 : (887515199/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (955475129/10000000000) := cos_encl2 _ (757/512) (isub (887515199/10000000000) (955475129/10000000000) (imul_nn (921492481/10000000000) (921497847/10000000000) pt58.1 hd4.1 (by norm_num)) (imul_px (-16988641/5000000000) (16988641/5000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9954249219/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4980297973/5000000000) := sin_encl2 _ (757/512) (iadd (9954249219/10000000000) (4980297973/5000000000) (imul_nn (9957393597/10000000000) (622340723/625000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-1572189/5000000000) (1572189/5000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (438977341/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (475157639/10000000000) := imul_nn (438977341/10000000000) (475157639/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4923509887/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (495340287/1000000000) := imul_nn (4923509887/10000000000) (495340287/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (17839405019/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17944580617/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (298408557/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15015929177/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5 : (897859/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901821/524288) := imul_nn (897859/524288) (901821/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3515/2048) (1981/524288) (by norm_num) hx5
  have hc5 : (-37184457/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-44143669/312500000) := cos_encl2 _ (3515/2048) (isub (-37184457/250000000) (-44143669/312500000) (imul_py (-72499651/500000000) (-362495667/2500000000) pt59.1 hd5.1 (by norm_num)) (imul_px (-1869263/500000000) (1869263/500000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1977753641/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1237474539/1250000000) := sin_encl2 _ (3515/2048) (iadd (1977753641/2000000000) (1237474539/1250000000) (imul_nn (9894246943/10000000000) (4947158787/5000000000) pt59.2 hd5.1 (by norm_num)) (imul_nx (-2739369/5000000000) (2739369/5000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-661007239/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-311919543/5000000000) := imul_px (-661007239/10000000000) (-311919543/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4367132553/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4399578179/10000000000) := imul_nn (4367132553/10000000000) (4399578179/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (858919889/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17320741531/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19287560403/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4853876839/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (499737/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (501991/262144) := imul_nn (499737/262144) (501991/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3913/2048) (1127/262144) (by norm_num) hx6
  have hc6 : (-421746571/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3292876273/10000000000) := cos_encl2 _ (3913/2048) (isub (-421746571/1250000000) (-3292876273/10000000000) (imul_py (-208339989/625000000) (-3333409017/10000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-5066593/1250000000) (5066593/1250000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1176704329/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (944238377/1000000000) := sin_encl2 _ (3913/2048) (iadd (1176704329/1250000000) (944238377/1000000000) (imul_nn (2356991409/2500000000) (4714026383/5000000000) pt60.2 hd6.1 (by norm_num)) (imul_nx (-3582751/2500000000) (3582751/2500000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-683906013/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-132562383/1000000000) := imul_px (-683906013/5000000000) (-132562383/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3789677279/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (765590461/2000000000) := imul_nn (3789677279/10000000000) (765590461/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (7905292877/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15995117701/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11538618841/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23243459661/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7 : (1085575/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1090425/524288) := imul_nn (1085575/524288) (1090425/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2125/1024) (2425/524288) (by norm_num) hx7
  have hc7 : (-4873306673/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1198067211/2500000000) := cos_encl2 _ (2125/1024) (isub (-4873306673/10000000000) (-1198067211/2500000000) (imul_py (-4832813607/10000000000) (-483276191/1000000000) pt61.1 hd7.1 (by norm_num)) (imul_px (-20246533/5000000000) (20246533/5000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2183050989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2194251057/2500000000) := sin_encl2 _ (2125/1024) (iadd (2183050989/2500000000) (2194251057/2500000000) (imul_nn (2188639317/2500000000) (2188662729/2500000000) pt61.2 hd7.1 (by norm_num)) (imul_nx (-698541/312500000) (698541/312500000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-913994807/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-445994683/2500000000) := imul_px (-913994807/5000000000) (-445994683/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (812666539/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (823069101/2500000000) := imul_nn (812666539/2500000000) (823069101/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (699129807/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14211138969/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13163951919/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5307147213/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp48 rp49 h1 h2
  have hx8 : (2320137/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2330871/1048576) := imul_nn (2320137/1048576) (2330871/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2271/1024) (5367/1048576) (by norm_num) hx8
  have hc8 : (-6068611677/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5986852789/10000000000) := cos_encl2 _ (2271/1024) (isub (-6068611677/10000000000) (-5986852789/10000000000) (imul_py (-94183933/156250000) (-3013846377/5000000000) pt62.1 hd8.1 (by norm_num)) (imul_px (-8167993/2000000000) (8167993/2000000000) pt62.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1589627763/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2002487017/2500000000) := sin_encl2 _ (2271/1024) (iadd (1589627763/2000000000) (2002487017/2500000000) (imul_nn (3989495591/5000000000) (7979095701/10000000000) pt62.2 hd8.1 (by norm_num)) (imul_nx (-30852367/10000000000) (30852367/10000000000) pt62.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2128221729/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1041281109/5000000000) := imul_px (-2128221729/10000000000) (-1041281109/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2764807183/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1404517741/5000000000) := imul_nn (2764807183/10000000000) (1404517741/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (11854374411/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12128576751/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29092711021/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29344771547/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp50 rp51 h1 h2
  have hx9 : (1225777/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1231311/524288) := imul_nn (1225777/524288) (1231311/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4799/2048) (2767/524288) (by norm_num) hx9
  have hc9 : (-438551783/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3470567663/5000000000) := cos_encl2 _ (4799/2048) (isub (-438551783/625000000) (-3470567663/5000000000) (imul_py (-279161221/400000000) (-6978933329/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_px (-37798003/10000000000) (37798003/10000000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7124989923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7198755201/10000000000) := sin_encl2 _ (4799/2048) (iadd (7124989923/10000000000) (7198755201/10000000000) (imul_nn (716182269/1000000000) (3580961217/5000000000) pt63.2 hd9.1 (by norm_num)) (imul_nx (-36832767/10000000000) (36832767/10000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-289869351/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1137166491/5000000000) := imul_px (-289869351/1250000000) (-1137166491/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (466914959/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1189539399/5000000000) := imul_nn (466914959/2000000000) (1189539399/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (9535419603/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9854243769/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3928410727/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6344770069/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10 : (1284555/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1290293/524288) := imul_nn (1284555/524288) (1290293/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5029/2048) (2869/524288) (by norm_num) hx10
  have hc10 : (-971544763/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7702913253/10000000000) := cos_encl2 _ (5029/2048) (isub (-971544763/1250000000) (-7702913253/10000000000) (imul_py (-1547538721/2000000000) (-967197219/1250000000) pt64.1 hd10.1 (by norm_num)) (imul_px (-34664499/10000000000) (34664499/10000000000) pt64.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6292237313/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1594254079/2500000000) := sin_encl2 _ (5029/2048) (iadd (6292237313/10000000000) (1594254079/2500000000) (imul_nn (6334579391/10000000000) (3167337119/5000000000) pt64.2 hd10.1 (by norm_num)) (imul_nx (-21171039/5000000000) (21171039/5000000000) pt64.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-487165801/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2392446671/10000000000) := imul_px (-487165801/2000000000) (-2392446671/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (977152521/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (12490837/62500000) := imul_nn (977152521/5000000000) (12490837/62500000) hp10 hs10 (by norm_num)
  have hS10 : (3549795299/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3730898549/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16690795429/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6744476853/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp54 rp55 h1 h2
  have hx11 : (2675449/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2687239/1048576) := imul_nn (2675449/1048576) (2687239/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5237/2048) (5895/1048576) (by norm_num) hx11
  have hc11 : (-4185549929/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8308930031/10000000000) := cos_encl2 _ (5237/2048) (isub (-4185549929/5000000000) (-8308930031/10000000000) (imul_py (-2085020211/2500000000) (-1667989809/2000000000) pt65.1 hd11.1 (by norm_num)) (imul_px (-15509507/5000000000) (15509507/5000000000) pt65.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5470547847/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1391102353/2500000000) := sin_encl2 _ (5237/2048) (iadd (5470547847/10000000000) (1391102353/2500000000) (imul_nn (689679379/1250000000) (5517522227/10000000000) pt65.2 hd11.1 (by norm_num)) (imul_nx (-9377437/2000000000) (9377437/2000000000) pt65.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-250045181/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-76835627/312500000) := imul_px (-250045181/1000000000) (-76835627/312500000) hp11 hc11 (by norm_num)
  have hi11 : (404704791/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (831045969/5000000000) := imul_nn (404704791/2500000000) (831045969/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1149784697/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2501528517/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17500205011/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35384476203/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12 : (1386249/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1392375/524288) := imul_nn (1386249/524288) (1392375/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5427/2048) (3063/524288) (by norm_num) hx12
  have hc12 : (-884294299/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2196907117/2500000000) := cos_encl2 _ (5427/2048) (isub (-884294299/1000000000) (-2196907117/2500000000) (imul_py (-176307219/200000000) (-2203802627/2500000000) pt66.1 hd12.1 (by norm_num)) (imul_px (-689551/250000000) (689551/250000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4669584559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4772667491/10000000000) := sin_encl2 _ (5427/2048) (iadd (4669584559/10000000000) (4772667491/10000000000) (imul_nn (4721085739/10000000000) (4721166311/10000000000) pt66.2 hd12.1 (by norm_num)) (imul_nx (-2575059/500000000) (2575059/500000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2528080361/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-497599223/2000000000) := imul_px (-2528080361/10000000000) (-497599223/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (1322075493/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (341110617/2500000000) := imul_nn (1322075493/10000000000) (341110617/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (2071058427/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2515060919/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7264497103/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36748918671/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1247706003/10000000000) (-1019349069/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (38649394743/10000000000) (3927540683/1000000000) hT hI12 (by norm_num)
  have e3 := icmul (-7584241083/2500000000) (-1492797669/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (883090551/1250000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8400104381/10000000000) := iadd (883090551/1250000000) (8400104381/10000000000) (iadd (1870084437/500000000) (38256057761/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2203735607/10000000000) (1343985679/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-2278863609/1250000000) (-17877473339/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (3966226479/2500000000) (1023331851/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (370789933/1000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2526987157/5000000000) := isub (370789933/1000000000) (2526987157/5000000000) (isub (10040604473/5000000000) (2091888023/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (883090551/1250000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (370789933/1000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (129/256) (65/128) (171/160) (149887/524288) (883090551/1250000000) (370789933/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (339/320) ≤ t) (h4 : t ≤ (681/640)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (339/320) ≤ t ∧ t ≤ (681/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp70 rp71 h1 h2
  have hx2 : (192447/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (193345/262144) := imul_nn (192447/262144) (193345/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1507/2048) (449/262144) (by norm_num) hx2
  have hc2 : (3700582841/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7424169513/10000000000) := cos_encl2 _ (1507/2048) (isub (3700582841/5000000000) (7424169513/10000000000) (imul_nn (92658277/125000000) (1482534607/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5748239/5000000000) (5748239/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6699393143/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (672479583/1000000000) := sin_encl2 _ (1507/2048) (iadd (6699393143/10000000000) (672479583/1000000000) (imul_nn (6712089563/10000000000) (671209941/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-634821/500000000) (634821/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (647129907/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5221330353/10000000000) := imul_nn (647129907/1250000000) (5221330353/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (585769573/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2364734569/5000000000) := imul_nn (585769573/1250000000) (2364734569/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1897129907/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15221330353/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (585769573/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2364734569/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp72 rp73 h1 h2
  have hx3 : (1220377/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1225959/1048576) := imul_nn (1220377/1048576) (1225959/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2389/2048) (2791/1048576) (by norm_num) hx3
  have hc3 : (3909198093/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3958154449/10000000000) := cos_encl2 _ (2389/2048) (isub (3909198093/10000000000) (3958154449/10000000000) (imul_nn (3933669303/10000000000) (3933683239/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2447121/1000000000) (2447121/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9183306793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2301069993/2500000000) := sin_encl2 _ (2389/2048) (iadd (9183306793/10000000000) (2301069993/2500000000) (imul_nn (4596888549/5000000000) (9193809667/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2094061/2000000000) (2094061/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (11092819/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2265712147/10000000000) := imul_nn (11092819/50000000) (2265712147/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (104234943/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5268679937/10000000000) := imul_nn (104234943/200000000) (5268679937/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1087225191/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6994817/4000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4948951867/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (399925963/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4 : (1539577/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1546759/1048576) := imul_nn (1539577/1048576) (1546759/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1507/1024) (3591/1048576) (by norm_num) hx4
  have hc4 : (955460137/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (204724533/2000000000) := cos_encl2 _ (1507/1024) (isub (955460137/10000000000) (204724533/2000000000) (imul_nn (989538499/10000000000) (989544303/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-17039181/5000000000) (17039181/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9947472467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4977154249/5000000000) := sin_encl2 _ (1507/1024) (iadd (9947472467/10000000000) (4977154249/5000000000) (imul_nn (1990172261/2000000000) (497545983/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1694419/5000000000) (1694419/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (467493159/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (50629829/1000000000) := imul_nn (467493159/10000000000) (50629829/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2433578941/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (196941687/400000000) := imul_nn (2433578941/5000000000) (196941687/400000000) hp4 hs4 (by norm_num)
  have hS4 : (3572619243/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1799334079/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (922816351/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11937353/8000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp76 rp77 h1 h2
  have hx5 : (446955/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (449045/262144) := imul_nn (446955/262144) (449045/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (875/512) (1045/262144) (by norm_num) hx5
  have hc5 : (-708485103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-334498027/2500000000) := cos_encl2 _ (875/512) (isub (-708485103/5000000000) (-334498027/2500000000) (imul_py (-137748663/1000000000) (-344368921/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4935447/1250000000) (4935447/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1979820461/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2477540829/2500000000) := sin_encl2 _ (875/512) (iadd (1979820461/2000000000) (2477540829/2500000000) (imul_nn (9904593461/10000000000) (61904201/62500000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1372789/2500000000) (1372789/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-625770649/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-116701651/2000000000) := imul_px (-625770649/10000000000) (-116701651/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4317071739/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (875316827/2000000000) := imul_nn (4317071739/10000000000) (875316827/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (8618662783/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3481966507/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3816426671/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3859655077/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp78 rp79 h1 h2
  have hx6 : (1990347/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1999157/1048576) := imul_nn (1990347/1048576) (1999157/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (487/256) (4405/1048576) (by norm_num) hx6
  have hc6 : (-3294787193/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3215315439/10000000000) := cos_encl2 _ (487/256) (isub (-3294787193/10000000000) (-3215315439/10000000000) (imul_py (-1627532839/5000000000) (-1627518477/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7944303/2000000000) (7944303/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4720820019/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1893814423/2000000000) := sin_encl2 _ (487/256) (iadd (4720820019/5000000000) (1893814423/2000000000) (imul_nn (9455314359/10000000000) (4727698897/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-13674321/10000000000) (13674321/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-663197049/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1276407067/10000000000) := imul_px (-663197049/5000000000) (-1276407067/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1874058129/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3811997749/10000000000) := imul_nn (1874058129/5000000000) (3811997749/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3977732867/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4033356367/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22830249613/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11555136567/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp80 rp81 h1 h2
  have hx7 : (2161393/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2171151/1048576) := imul_nn (2161393/1048576) (2171151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4231/2048) (4879/1048576) (by norm_num) hx7
  have hc7 : (-2396164471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-23551967/50000000) := cos_encl2 _ (4231/2048) (isub (-2396164471/5000000000) (-23551967/50000000) (imul_py (-4751386889/10000000000) (-4751335453/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-40942053/10000000000) (40942053/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8776905849/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (882121729/1000000000) := sin_encl2 _ (4231/2048) (iadd (8776905849/10000000000) (882121729/1000000000) (imul_nn (8799013943/10000000000) (2199777299/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-11054047/5000000000) (11054047/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1784002533/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1727043771/10000000000) := imul_px (-1784002533/10000000000) (-1727043771/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (643602319/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (820951263/2500000000) := imul_nn (643602319/2000000000) (820951263/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2825385787/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14406381697/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3256032651/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13197039093/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp82 rp83 h1 h2
  have hx8 : (577479/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (580153/262144) := imul_nn (577479/262144) (580153/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2261/1024) (1337/262144) (by norm_num) hx8
  have hc8 : (-46801237/78125000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5908493621/10000000000) := cos_encl2 _ (2261/1024) (isub (-46801237/78125000) (-5908493621/10000000000) (imul_py (-594956467/1000000000) (-5949487287/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20496833/5000000000) (20496833/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (2001782611/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4033961761/5000000000) := sin_encl2 _ (2261/1024) (iadd (2001782611/2500000000) (4033961761/5000000000) (imul_nn (8037474713/10000000000) (8037579253/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-30344269/10000000000) (30344269/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2083853/10000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2022184697/10000000000) := imul_px (-2083853/10000000) (-2022184697/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (85638879/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2806477409/10000000000) := imul_nn (85638879/312500000) (2806477409/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2408615187/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12384197/10000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3598588167/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5840111119/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp84 rp85 h1 h2
  have hx9 : (1220377/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1225959/524288) := imul_nn (1220377/524288) (1225959/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2389/1024) (2791/524288) (by norm_num) hx9
  have hc9 : (-108495813/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3433312299/5000000000) := cos_encl2 _ (2389/1024) (isub (-108495813/156250000) (-3433312299/5000000000) (imul_py (-6905227237/10000000000) (-6905129393/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-7700959/2000000000) (7700959/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (143924903/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (454366647/625000000) := sin_encl2 _ (2389/1024) (iadd (143924903/200000000) (454366647/625000000) (imul_nn (3616502253/5000000000) (1808276749/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-9189839/2500000000) (9189839/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2275185889/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2211626709/10000000000) := imul_px (-2275185889/10000000000) (-2211626709/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (115889603/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (476409437/2000000000) := imul_nn (115889603/500000000) (476409437/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (4883945023/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10172570291/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7776624349/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1579130139/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp86 rp87 h1 h2
  have hx10 : (79931/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (80293/32768) := imul_nn (79931/32768) (80293/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5007/2048) (181/32768) (by norm_num) hx10
  have hc10 : (-7704648039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-119275553/156250000) := cos_encl2 _ (5007/2048) (isub (-7704648039/10000000000) (-119275553/156250000) (imul_py (-1533840043/2000000000) (-479317701/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2215489/625000000) (2215489/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (318748339/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (51678313/80000000) := sin_encl2 _ (5007/2048) (iadd (318748339/500000000) (51678313/80000000) (imul_nn (6417329001/10000000000) (802178363/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-42362221/10000000000) (42362221/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-95719511/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1164330307/5000000000) := imul_px (-95719511/400000000) (-1164330307/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1944700433/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2006346861/10000000000) := imul_nn (1944700433/10000000000) (2006346861/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (7374902271/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7843909677/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33051197829/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33588949641/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp88 rp89 h1 h2
  have hx11 : (1331833/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1337735/524288) := imul_nn (1331833/524288) (1337735/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2607/1024) (2951/524288) (by norm_num) hx11
  have hc11 : (-8309172921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-412293983/500000000) := cos_encl2 _ (2607/1024) (isub (-8309172921/10000000000) (-412293983/500000000) (imul_py (-2069397963/2500000000) (-8277460729/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-31581069/10000000000) (31581069/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2782077659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (707178309/1250000000) := sin_encl2 _ (2607/1024) (iadd (2782077659/5000000000) (707178309/1250000000) (imul_nn (1122149291/2000000000) (1122167067/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-46591137/10000000000) (46591137/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-153675901/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1197398421/5000000000) := imul_px (-153675901/625000000) (-1197398421/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1615961199/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1674121107/10000000000) := imul_nn (1615961199/10000000000) (1674121107/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (983217571/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1089822567/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8666789757/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8815767687/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp90 rp91 h1 h2
  have hx12 : (345017/131072) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (346567/131072) := imul_nn (345017/131072) (346567/131072) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5403/2048) (775/131072) (by norm_num) hx12
  have hc12 : (-549247179/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8730753521/10000000000) := cos_encl2 _ (5403/2048) (isub (-549247179/625000000) (-8730753521/10000000000) (imul_py (-8759430753/10000000000) (-136863713/156250000) pt30.1 hd12.1 (by norm_num)) (imul_px (-28524111/10000000000) (28524111/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4772267861/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4875937379/10000000000) := sin_encl2 _ (5403/2048) (iadd (4772267861/10000000000) (4875937379/10000000000) (imul_nn (964812091/2000000000) (964828957/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-25896297/5000000000) (25896297/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1244045573/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2424368471/10000000000) := imul_px (-1244045573/5000000000) (-2424368471/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (662585177/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1380500561/10000000000) := imul_nn (662585177/5000000000) (1380500561/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2427996709/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (756186091/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17996164691/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36643571309/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp92 rp93 h1 h2
  have hx13 : (712251/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (715461/262144) := imul_nn (712251/262144) (715461/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5577/2048) (1605/262144) (by norm_num) hx13
  have hc13 : (-9162085059/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4556078189/5000000000) := cos_encl2 _ (5577/2048) (isub (-9162085059/10000000000) (-4556078189/5000000000) (imul_py (-9137206349/10000000000) (-571064693/625000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-2487871/1000000000) (2487871/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (4007410079/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1029843241/2500000000) := sin_encl2 _ (5577/2048) (iadd (4007410079/10000000000) (1029843241/2500000000) (imul_nn (25395959/62500000) (4063429603/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-55943361/10000000000) (55943361/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2490693071/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2427973061/10000000000) := imul_px (-2490693071/10000000000) (-2427973061/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (266947891/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (55992133/500000000) := imul_nn (266947891/2500000000) (55992133/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-31348181/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (596771303/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18530060473/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37763413969/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp95 rp96 h1 h2
  have hx14 : (1465591/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1472265/524288) := imul_nn (1465591/524288) (1472265/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2869/1024) (3337/524288) (by norm_num) hx14
  have hc14 : (-4724656631/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2351672597/2500000000) := cos_encl2 _ (2869/1024) (isub (-4724656631/5000000000) (-2351672597/2500000000) (imul_py (-9428097311/10000000000) (-9427906339/10000000000) pt94.1 hd14.1 (by norm_num)) (imul_px (-21215951/10000000000) (21215951/10000000000) pt94.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (3273238149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1696660999/5000000000) := sin_encl2 _ (2869/1024) (iadd (3273238149/10000000000) (1696660999/5000000000) (imul_nn (1666623157/5000000000) (3333313833/10000000000) pt94.2 hd14.1 (by norm_num)) (imul_nx (-12001633/2000000000) (12001633/2000000000) pt94.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-494780219/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2412483653/10000000000) := imul_px (-494780219/2000000000) (-2412483653/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (839469909/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (444198577/5000000000) := imul_nn (839469909/10000000000) (444198577/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2536597457/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-36314247/200000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7579918171/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38651811123/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (879485669/10000000000) (1248481561/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (20074939531/5000000000) (20563971387/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-3463461533/1000000000) (-16887385571/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6394749401/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8601653193/10000000000) := iadd (6394749401/10000000000) (8601653193/10000000000) (iadd (41029364731/10000000000) (8475284867/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-337387279/1250000000) (-192352027/1000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1188996143/625000000) (-229470179/125000000) hM hI14 (by norm_num)
  have f3 := icmul (5876289363/5000000000) (3109390039/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (805238983/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1336959823/2500000000) := isub (805238983/2500000000) (1336959823/2500000000) (isub (1957314511/1250000000) (8550209009/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6394749401/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (805238983/2500000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (65/128) (33/64) (681/640) (4392401/16777216) (6394749401/10000000000) (805238983/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (681/640) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (681/640) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp70 rp71 h1 h2
  have hx2 : (773379/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (776957/1048576) := imul_nn (773379/1048576) (776957/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (757/1024) (1789/1048576) (by norm_num) hx2
  have hc2 : (7378182447/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (462573929/625000000) := cos_encl2 _ (757/1024) (isub (7378182447/10000000000) (462573929/625000000) (imul_nn (7389677277/10000000000) (3694844017/5000000000) pt56.1 hd2.1 (by norm_num)) (imul_px (-1149483/1000000000) (1149483/1000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (210149341/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6750004159/10000000000) := sin_encl2 _ (757/1024) (iadd (210149341/312500000) (6750004159/10000000000) (imul_nn (842173329/1250000000) (6737396439/10000000000) pt56.2 hd2.1 (by norm_num)) (imul_px (-315193/250000000) (315193/250000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (32256017/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1041032823/2000000000) := imul_nn (32256017/62500000) (1041032823/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4703913669/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (148349933/312500000) := imul_nn (4703913669/10000000000) (148349933/312500000) hp2 hs2 (by norm_num)
  have hS2 : (94756017/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3041032823/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4703913669/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (148349933/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp72 rp73 h1 h2
  have hx3 : (1225399/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231177/1048576) := imul_nn (1225399/1048576) (1231177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2399/2048) (2889/1048576) (by norm_num) hx3
  have hc3 : (482918379/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3914127957/10000000000) := cos_encl2 _ (2399/2048) (isub (482918379/1250000000) (3914127957/10000000000) (imul_nn (1944365057/5000000000) (31109959/80000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-12691541/5000000000) (12691541/5000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4601079163/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1844724313/2000000000) := sin_encl2 _ (2399/2048) (iadd (4601079163/5000000000) (1844724313/2000000000) (imul_nn (9212872461/10000000000) (921290743/1000000000) pt57.2 hd3.1 (by norm_num)) (imul_px (-2142827/2000000000) (2142827/2000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1096271111/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (448102133/2000000000) := imul_nn (1096271111/5000000000) (448102133/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (652805731/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (263987569/500000000) := imul_nn (652805731/1250000000) (263987569/500000000) hp3 hs3 (by norm_num)
  have hS3 : (8676752471/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (872283739/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9926359517/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2506737309/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4 : (773379/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (776957/524288) := imul_nn (773379/524288) (776957/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (757/512) (1789/524288) (by norm_num) hx4
  have hc4 : (887515199/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (955475129/10000000000) := cos_encl2 _ (757/512) (isub (887515199/10000000000) (955475129/10000000000) (imul_nn (921492481/10000000000) (921497847/10000000000) pt58.1 hd4.1 (by norm_num)) (imul_px (-16988641/5000000000) (16988641/5000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9954249219/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4980297973/5000000000) := sin_encl2 _ (757/512) (iadd (9954249219/10000000000) (4980297973/5000000000) (imul_nn (9957393597/10000000000) (622340723/625000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-1572189/5000000000) (1572189/5000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (21712433/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (7384243/156250000) := imul_nn (21712433/500000000) (7384243/156250000) hp4 hc4 (by norm_num)
  have hi4 : (4870473651/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1231663009/2500000000) := imul_nn (4870473651/10000000000) (1231663009/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (8893876801/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4479566583/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (924802073/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1869200159/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp76 rp77 h1 h2
  have hx5 : (897859/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901821/524288) := imul_nn (897859/524288) (901821/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3515/2048) (1981/524288) (by norm_num) hx5
  have hc5 : (-37184457/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-44143669/312500000) := cos_encl2 _ (3515/2048) (isub (-37184457/250000000) (-44143669/312500000) (imul_py (-72499651/500000000) (-362495667/2500000000) pt59.1 hd5.1 (by norm_num)) (imul_px (-1869263/500000000) (1869263/500000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1977753641/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1237474539/1250000000) := sin_encl2 _ (3515/2048) (iadd (1977753641/2000000000) (1237474539/1250000000) (imul_nn (9894246943/10000000000) (4947158787/5000000000) pt59.2 hd5.1 (by norm_num)) (imul_nx (-2739369/5000000000) (2739369/5000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-656864673/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-308022089/5000000000) := imul_px (-656864673/10000000000) (-308022089/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2156282481/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2186002899/5000000000) := imul_nn (2156282481/5000000000) (2186002899/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (17130888929/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8651111077/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1910939813/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1932560707/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp78 rp79 h1 h2
  have hx6 : (499737/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (501991/262144) := imul_nn (499737/262144) (501991/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3913/2048) (1127/262144) (by norm_num) hx6
  have hc6 : (-421746571/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3292876273/10000000000) := cos_encl2 _ (3913/2048) (isub (-421746571/1250000000) (-3292876273/10000000000) (imul_py (-208339989/625000000) (-3333409017/10000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-5066593/1250000000) (5066593/1250000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1176704329/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (944238377/1000000000) := sin_encl2 _ (3913/2048) (iadd (1176704329/1250000000) (944238377/1000000000) (imul_nn (2356991409/2500000000) (4714026383/5000000000) pt60.2 hd6.1 (by norm_num)) (imul_nx (-3582751/2500000000) (3582751/2500000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-679136017/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1307196953/10000000000) := imul_px (-679136017/5000000000) (-1307196953/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3736998749/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (118789179/312500000) := imul_nn (3736998749/10000000000) (118789179/312500000) hp6 hs6 (by norm_num)
  have hS6 : (3154523379/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15995025201/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22846396879/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11563430399/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp80 rp81 h1 h2
  have hx7 : (1085575/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1090425/524288) := imul_nn (1085575/524288) (1090425/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2125/1024) (2425/524288) (by norm_num) hx7
  have hc7 : (-4873306673/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1198067211/2500000000) := cos_encl2 _ (2125/1024) (isub (-4873306673/10000000000) (-1198067211/2500000000) (imul_py (-4832813607/10000000000) (-483276191/1000000000) pt61.1 hd7.1 (by norm_num)) (imul_px (-20246533/5000000000) (20246533/5000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2183050989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2194251057/2500000000) := sin_encl2 _ (2125/1024) (iadd (2183050989/2500000000) (2194251057/2500000000) (imul_nn (2188639317/2500000000) (2188662729/2500000000) pt61.2 hd7.1 (by norm_num)) (imul_nx (-698541/312500000) (698541/312500000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-72565899/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1757063021/10000000000) := imul_px (-72565899/400000000) (-1757063021/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1600810927/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (816836551/2500000000) := imul_nn (1600810927/5000000000) (816836551/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (697923471/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (711898109/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26048018733/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13197103501/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp82 rp83 h1 h2
  have hx8 : (2320137/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2330871/1048576) := imul_nn (2320137/1048576) (2330871/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2271/1024) (5367/1048576) (by norm_num) hx8
  have hc8 : (-6068611677/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5986852789/10000000000) := cos_encl2 _ (2271/1024) (isub (-6068611677/10000000000) (-5986852789/10000000000) (imul_py (-94183933/156250000) (-3013846377/5000000000) pt62.1 hd8.1 (by norm_num)) (imul_px (-8167993/2000000000) (8167993/2000000000) pt62.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1589627763/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2002487017/2500000000) := sin_encl2 _ (2271/1024) (iadd (1589627763/2000000000) (2002487017/2500000000) (imul_nn (3989495591/5000000000) (7979095701/10000000000) pt62.2 hd8.1 (by norm_num)) (imul_nx (-30852367/10000000000) (30852367/10000000000) pt62.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2111004341/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1024501579/5000000000) := imul_px (-2111004341/10000000000) (-1024501579/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (340031777/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2786310287/10000000000) := imul_nn (340031777/1250000000) (2786310287/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11847465079/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6094479511/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28768272949/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29180517289/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp84 rp85 h1 h2
  have hx9 : (1225777/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1231311/524288) := imul_nn (1225777/524288) (1231311/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4799/2048) (2767/524288) (by norm_num) hx9
  have hc9 : (-438551783/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3470567663/5000000000) := cos_encl2 _ (4799/2048) (isub (-438551783/625000000) (-3470567663/5000000000) (imul_py (-279161221/400000000) (-6978933329/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_px (-37798003/10000000000) (37798003/10000000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7124989923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7198755201/10000000000) := sin_encl2 _ (4799/2048) (iadd (7124989923/10000000000) (7198755201/10000000000) (imul_nn (716182269/1000000000) (3580961217/5000000000) pt63.2 hd9.1 (by norm_num)) (imul_nx (-36832767/10000000000) (36832767/10000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-459827343/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2235625387/10000000000) := imul_px (-459827343/2000000000) (-2235625387/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (91793677/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1179373439/5000000000) := imul_nn (91793677/400000000) (1179373439/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2387082091/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1990666727/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15531557437/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31539264167/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp86 rp87 h1 h2
  have hx10 : (1284555/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1290293/524288) := imul_nn (1284555/524288) (1290293/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5029/2048) (2869/524288) (by norm_num) hx10
  have hc10 : (-971544763/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7702913253/10000000000) := cos_encl2 _ (5029/2048) (isub (-971544763/1250000000) (-7702913253/10000000000) (imul_py (-1547538721/2000000000) (-967197219/1250000000) pt64.1 hd10.1 (by norm_num)) (imul_px (-34664499/10000000000) (34664499/10000000000) pt64.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6292237313/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1594254079/2500000000) := sin_encl2 _ (5029/2048) (iadd (6292237313/10000000000) (1594254079/2500000000) (imul_nn (6334579391/10000000000) (3167337119/5000000000) pt64.2 hd10.1 (by norm_num)) (imul_nx (-21171039/5000000000) (21171039/5000000000) pt64.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1207008927/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-293724251/1250000000) := imul_px (-1207008927/5000000000) (-293724251/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1919463591/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (990319221/5000000000) := imul_nn (1919463591/10000000000) (990319221/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (713431051/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7603539627/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6596515693/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33519902609/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp88 rp89 h1 h2
  have hx11 : (2675449/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2687239/1048576) := imul_nn (2675449/1048576) (2687239/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5237/2048) (5895/1048576) (by norm_num) hx11
  have hc11 : (-4185549929/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8308930031/10000000000) := cos_encl2 _ (5237/2048) (isub (-4185549929/5000000000) (-8308930031/10000000000) (imul_py (-2085020211/2500000000) (-1667989809/2000000000) pt65.1 hd11.1 (by norm_num)) (imul_px (-15509507/5000000000) (15509507/5000000000) pt65.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5470547847/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1391102353/2500000000) := sin_encl2 _ (5237/2048) (iadd (5470547847/10000000000) (1391102353/2500000000) (imul_nn (689679379/1250000000) (5517522227/10000000000) pt65.2 hd11.1 (by norm_num)) (imul_nx (-9377437/2000000000) (9377437/2000000000) pt65.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2477139567/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2413108149/10000000000) := imul_px (-2477139567/10000000000) (-2413108149/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (794387697/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (823297951/5000000000) := imul_nn (794387697/5000000000) (823297951/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (4657170943/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2595215739/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34571353859/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35166498511/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp90 rp91 h1 h2
  have hx12 : (1386249/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1392375/524288) := imul_nn (1386249/524288) (1392375/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5427/2048) (3063/524288) (by norm_num) hx12
  have hc12 : (-884294299/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2196907117/2500000000) := cos_encl2 _ (5427/2048) (isub (-884294299/1000000000) (-2196907117/2500000000) (imul_py (-176307219/200000000) (-2203802627/2500000000) pt66.1 hd12.1 (by norm_num)) (imul_px (-689551/250000000) (689551/250000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4669584559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4772667491/10000000000) := sin_encl2 _ (5427/2048) (iadd (4669584559/10000000000) (4772667491/10000000000) (imul_nn (4721085739/10000000000) (4721166311/10000000000) pt66.2 hd12.1 (by norm_num)) (imul_nx (-2575059/500000000) (2575059/500000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-625914917/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-244016159/1000000000) := imul_px (-625914917/2500000000) (-244016159/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (81041069/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (675631129/5000000000) := imul_nn (81041069/625000000) (675631129/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (86140451/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (42972967/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35868010963/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36517760769/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp92 rp93 h1 h2
  have hx13 : (2861843/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2874605/1048576) := imul_nn (2861843/1048576) (2874605/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2801/1024) (6381/1048576) (by norm_num) hx13
  have hc13 : (-4605086881/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1145238709/1250000000) := cos_encl2 _ (2801/1024) (isub (-4605086881/5000000000) (-1145238709/1250000000) (imul_py (-9186126763/10000000000) (-9185956671/10000000000) pt67.1 hd13.1 (by norm_num)) (imul_px (-24046999/10000000000) (24046999/10000000000) pt67.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1947808539/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4007492683/10000000000) := sin_encl2 _ (2801/1024) (iadd (1947808539/5000000000) (4007492683/10000000000) (imul_nn (493939787/1250000000) (790318293/2000000000) pt67.2 hd13.1 (by norm_num)) (imul_nx (-27950609/5000000000) (27950609/5000000000) pt67.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1251882941/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2441230039/10000000000) := imul_px (-1251882941/5000000000) (-2441230039/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1038003841/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1089428247/10000000000) := imul_nn (1038003841/10000000000) (1089428247/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-350254607/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (309039849/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9226503701/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4700898627/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp95 rp96 h1 h2
  have hx14 : (2944529/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2957807/1048576) := imul_nn (2944529/1048576) (2957807/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1441/512) (6639/1048576) (by norm_num) hx14
  have hc14 : (-9489999059/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1181139861/1250000000) := cos_encl2 _ (1441/512) (isub (-9489999059/10000000000) (-1181139861/1250000000) (imul_py (-9469653877/10000000000) (-946946407/1000000000) pt97.1 hd14.1 (by norm_num)) (imul_px (-10172591/5000000000) (10172591/5000000000) pt97.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (3153334803/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (409164047/1250000000) := sin_encl2 _ (1441/512) (iadd (3153334803/10000000000) (409164047/1250000000) (imul_nn (642658277/2000000000) (1606677897/5000000000) pt97.2 hd14.1 (by norm_num)) (imul_nx (-29978291/5000000000) (29978291/5000000000) pt97.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1242276471/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-302920633/1250000000) := imul_px (-1242276471/5000000000) (-302920633/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (404359469/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (171395547/2000000000) := imul_nn (404359469/5000000000) (171395547/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2834807549/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-422865043/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18857366871/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38464166751/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp99 rp100 h1 h2
  have hx15 : (3021117/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3034819/1048576) := imul_nn (3021117/1048576) (3034819/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2957/1024) (6851/1048576) (by norm_num) hx15
  have hc15 : (-9695819521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9662790841/10000000000) := cos_encl2 _ (2957/1024) (isub (-9695819521/10000000000) (-9662790841/10000000000) (imul_py (-9679408481/10000000000) (-9679201881/10000000000) pt98.1 hd15.1 (by norm_num)) (imul_px (-102569/62500000) (102569/62500000) pt98.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (2448487313/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1287512067/5000000000) := sin_encl2 _ (2957/1024) (iadd (2448487313/10000000000) (1287512067/5000000000) (imul_nn (2511728917/10000000000) (251178253/1000000000) pt98.2 hd15.1 (by norm_num)) (imul_nx (-15810401/2500000000) (15810401/2500000000) pt98.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1225521477/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1195777289/5000000000) := imul_px (-1225521477/5000000000) (-1195777289/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (303002059/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (162737527/2500000000) := imul_nn (303002059/5000000000) (162737527/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-5285850503/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4505879793/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1916036893/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (39115116859/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp102 rp103 h1 h2
  have hx16 : (3093175/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3107145/1048576) := imul_nn (3093175/1048576) (3107145/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6055/2048) (6985/1048576) (by norm_num) hx16
  have hc16 : (-9841527797/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9816796319/10000000000) := cos_encl2 _ (6055/2048) (isub (-9841527797/10000000000) (-9816796319/10000000000) (imul_py (-9829271101/10000000000) (-1965810603/2000000000) pt101.1 hd16.1 (by norm_num)) (imul_px (-1532087/1250000000) (1532087/1250000000) pt101.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (221804503/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1905430559/10000000000) := sin_encl2 _ (6055/2048) (iadd (221804503/1250000000) (1905430559/10000000000) (imul_nn (1839912879/10000000000) (229994213/1250000000) pt101.2 hd16.1 (by norm_num)) (imul_nx (-13095371/2000000000) (13095371/2000000000) pt101.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2407662379/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2350147761/10000000000) := imul_px (-2407662379/10000000000) (-2350147761/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (424801199/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (233075269/5000000000) := imul_nn (424801199/10000000000) (233075269/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-3846756441/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3428013777/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (38745539059/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (39581267397/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (1660444173/5000000000) (473331359/1250000000) hM hS16 (by norm_num)
  have e2 := imul_nn (20613837577/5000000000) (42302479531/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2407662379/625000000) (-2350147761/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1506491359/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (8486766227/10000000000) := iadd (1506491359/2500000000) (8486766227/10000000000) (iadd (89097127/20000000) (46089130403/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8222441893/10000000000) (-7295241819/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-19481405047/10000000000) (-18767370481/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (424801199/625000000) (233075269/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (154325999/500000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1347336011/2500000000) := isub (154325999/500000000) (1347336011/2500000000) (isub (2636232147/2500000000) (3046540807/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1506491359/2500000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (154325999/500000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (65/128) (33/64) (171/160) (4104431/16777216) (1506491359/2500000000) (154325999/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (339/320) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (681/640) with g2 | g2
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
    rcases le_total t (681/640) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (339/320) ≤ |s.im| → |s.im| ≤ (171/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c39
end EM

#print axioms EM.RB_T120_c39.zeta_ne_zero_rect
