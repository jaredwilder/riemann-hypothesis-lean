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

namespace RB_T120_c41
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

theorem pt0 : ((3684958941/5000000000) ≤ Real.cos (95/128) ∧ Real.cos (95/128) ≤ (7369917883/10000000000)) ∧ ((675901697/1000000000) ≤ Real.sin (95/128) ∧ Real.sin (95/128) ≤ (6759016971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((383920563/1000000000) ≤ Real.cos (1205/1024) ∧ Real.cos (1205/1024) ≤ (3839205631/10000000000)) ∧ ((2308415313/2500000000) ≤ Real.sin (1205/1024) ∧ Real.sin (1205/1024) ≤ (9233661253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((429136613/5000000000) ≤ Real.cos (3041/2048) ∧ Real.cos (3041/2048) ≤ (858273227/10000000000)) ∧ ((9963100273/10000000000) ≤ Real.sin (3041/2048) ∧ Real.sin (3041/2048) ≤ (4981550137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-761210813/5000000000) ≤ Real.cos (1765/1024) ∧ Real.cos (1765/1024) ≤ (-12179373/80000000)) ∧ ((9883432217/10000000000) ≤ Real.sin (1765/1024) ∧ Real.sin (1765/1024) ≤ (4941716109/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-106612009/312500000) ≤ Real.cos (1965/1024) ∧ Real.cos (1965/1024) ≤ (-3411584287/10000000000)) ∧ ((9400058119/10000000000) ≤ Real.sin (1965/1024) ∧ Real.sin (1965/1024) ≤ (235001453/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4913824371/10000000000) ≤ Real.cos (4269/2048) ∧ Real.cos (4269/2048) ≤ (-491382437/1000000000)) ∧ ((1741887827/2000000000) ≤ Real.sin (4269/2048) ∧ Real.sin (4269/2048) ≤ (272169973/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6101536063/10000000000) ≤ Real.cos (4561/2048) ∧ Real.cos (4561/2048) ≤ (-3050768031/5000000000)) ∧ ((7922831417/10000000000) ≤ Real.sin (4561/2048) ∧ Real.sin (4561/2048) ≤ (3961415709/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-282084001/400000000) ≤ Real.cos (1205/512) ∧ Real.cos (1205/512) ≤ (-881512503/1250000000)) ∧ ((3544992427/5000000000) ≤ Real.sin (1205/512) ∧ Real.sin (1205/512) ≤ (1417996971/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-1561058823/2000000000) ≤ Real.cos (5051/2048) ∧ Real.cos (5051/2048) ≤ (-3902647057/5000000000)) ∧ ((625119059/1000000000) ≤ Real.sin (5051/2048) ∧ Real.sin (5051/2048) ≤ (6251190591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8401517969/10000000000) ≤ Real.cos (1315/512) ∧ Real.cos (1315/512) ≤ (-525094873/625000000)) ∧ ((5423513237/10000000000) ≤ Real.sin (1315/512) ∧ Real.sin (1315/512) ≤ (2711756619/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1774016111/2000000000) ≤ Real.cos (5451/2048) ∧ Real.cos (5451/2048) ≤ (-4435040277/5000000000)) ∧ ((461753949/1000000000) ≤ Real.sin (5451/2048) ∧ Real.sin (5451/2048) ≤ (4617539491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4615901331/5000000000) ≤ Real.cos (2813/1024) ∧ Real.cos (2813/1024) ≤ (-9231802661/10000000000)) ∧ ((3843672673/10000000000) ≤ Real.sin (2813/1024) ∧ Real.sin (2813/1024) ≤ (1921836337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4754086451/5000000000) ≤ Real.cos (5789/2048) ∧ Real.cos (5789/2048) ≤ (-9508172901/10000000000)) ∧ ((774380723/2500000000) ≤ Real.sin (5789/2048) ∧ Real.sin (5789/2048) ≤ (3097522893/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((7346772769/10000000000) ≤ Real.cos (1527/2048) ∧ Real.cos (1527/2048) ≤ (734677277/1000000000)) ∧ ((6784167589/10000000000) ≤ Real.sin (1527/2048) ∧ Real.sin (1527/2048) ≤ (678416759/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((1897036903/5000000000) ≤ Real.cos (605/512) ∧ Real.cos (605/512) ≤ (3794073807/10000000000)) ∧ ((370091889/400000000) ≤ Real.sin (605/512) ∧ Real.sin (605/512) ≤ (4626148613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((99376753/1250000000) ≤ Real.cos (1527/1024) ∧ Real.cos (1527/1024) ≤ (31800561/400000000)) ∧ ((9968347541/10000000000) ≤ Real.sin (1527/1024) ∧ Real.sin (1527/1024) ≤ (4984173771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-319917739/2000000000) ≤ Real.cos (1773/1024) ∧ Real.cos (1773/1024) ≤ (-799794347/5000000000)) ∧ ((4935618401/5000000000) ≤ Real.sin (1773/1024) ∧ Real.sin (1773/1024) ≤ (9871236803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-698813831/2000000000) ≤ Real.cos (987/512) ∧ Real.cos (987/512) ≤ (-1747034577/5000000000)) ∧ ((4684855407/5000000000) ≤ Real.sin (987/512) ∧ Real.sin (987/512) ≤ (1873942163/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-4990181401/10000000000) ≤ Real.cos (4287/2048) ∧ Real.cos (4287/2048) ≤ (-24950907/50000000)) ∧ ((8462808/9765625) ≤ Real.sin (4287/2048) ∧ Real.sin (4287/2048) ≤ (8665915393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-1544653823/2500000000) ≤ Real.cos (4581/2048) ∧ Real.cos (4581/2048) ≤ (-6178615291/10000000000)) ∧ ((491429329/625000000) ≤ Real.sin (4581/2048) ∧ Real.sin (4581/2048) ≤ (1572573853/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-7124428057/10000000000) ≤ Real.cos (4841/2048) ∧ Real.cos (4841/2048) ≤ (-890553507/1250000000)) ∧ ((3508650911/5000000000) ≤ Real.sin (4841/2048) ∧ Real.sin (4841/2048) ≤ (7017301823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-983999243/1250000000) ≤ Real.cos (5073/2048) ∧ Real.cos (5073/2048) ≤ (-7871993943/10000000000)) ∧ ((1541746399/2500000000) ≤ Real.sin (5073/2048) ∧ Real.sin (5073/2048) ≤ (6166985597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-2115473869/2500000000) ≤ Real.cos (5283/2048) ∧ Real.cos (5283/2048) ≤ (-338475819/400000000)) ∧ ((5328820223/10000000000) ≤ Real.sin (5283/2048) ∧ Real.sin (5283/2048) ≤ (5203926/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-1784716411/2000000000) ≤ Real.cos (5475/2048) ∧ Real.cos (5475/2048) ≤ (-4461791027/5000000000)) ∧ ((902655711/2000000000) ≤ Real.sin (5475/2048) ∧ Real.sin (5475/2048) ≤ (1128319639/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-1855606703/2000000000) ≤ Real.cos (5651/2048) ∧ Real.cos (5651/2048) ≤ (-4639016757/5000000000)) ∧ ((932674049/2500000000) ≤ Real.sin (5651/2048) ∧ Real.sin (5651/2048) ≤ (3730696197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-9545275117/10000000000) ≤ Real.cos (2907/1024) ∧ Real.cos (2907/1024) ≤ (-2386318779/2500000000)) ∧ ((298122843/1000000000) ≤ Real.sin (2907/1024) ∧ Real.sin (2907/1024) ≤ (2981228431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-1948011489/2000000000) ≤ Real.cos (2983/1024) ∧ Real.cos (2983/1024) ≤ (-2435014361/2500000000)) ∧ ((453046619/2000000000) ≤ Real.sin (2983/1024) ∧ Real.sin (2983/1024) ≤ (283154137/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-9710515479/10000000000) ≤ Real.cos (1485/512) ∧ Real.cos (1485/512) ≤ (-4855257739/5000000000)) ∧ ((149293769/625000000) ≤ Real.sin (1485/512) ∧ Real.sin (1485/512) ≤ (477740061/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-4926336707/5000000000) ≤ Real.cos (3041/1024) ∧ Real.cos (3041/1024) ≤ (-9852673413/10000000000)) ∧ ((1710212443/10000000000) ≤ Real.sin (3041/1024) ∧ Real.sin (3041/1024) ≤ (427553111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-9942890001/10000000000) ≤ Real.cos (6215/2048) ∧ Real.cos (6215/2048) ≤ (-994289/1000000)) ∧ ((533605291/5000000000) ≤ Real.sin (6215/2048) ∧ Real.sin (6215/2048) ≤ (1067210583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-9874363287/10000000000) ≤ Real.cos (6109/2048) ∧ Real.cos (6109/2048) ≤ (-4937181643/5000000000)) ∧ ((1580173941/10000000000) ≤ Real.sin (6109/2048) ∧ Real.sin (6109/2048) ≤ (790086971/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-1991219041/2000000000) ≤ Real.cos (3121/1024) ∧ Real.cos (3121/1024) ≤ (-2489023801/2500000000)) ∧ ((468019307/5000000000) ≤ Real.sin (3121/1024) ∧ Real.sin (3121/1024) ≤ (187207723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-9994810563/10000000000) ≤ Real.cos (199/64) ∧ Real.cos (199/64) ≤ (-4997405281/5000000000)) ∧ ((322120803/10000000000) ≤ Real.sin (199/64) ∧ Real.sin (199/64) ≤ (80530201/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (171/160) ≤ t) (h4 : t ≤ (687/640)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (687/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (388143/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (390097/524288) := imul_nn (388143/524288) (390097/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (95/128) (977/524288) (by norm_num) hx2
  have hc2 : (3678654897/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3691256587/5000000000) := cos_encl2 _ (95/128) (isub (3678654897/5000000000) (3691256587/5000000000) (imul_nn (1473981017/2000000000) (7369917883/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12595291/10000000000) (12595291/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3372635771/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6772750663/10000000000) := sin_encl2 _ (95/128) (iadd (3372635771/5000000000) (6772750663/10000000000) (imul_nn (3379502617/5000000000) (6759016971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3433423/2500000000) (3433423/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (32427097/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5220226359/10000000000) := imul_nn (32427097/62500000) (5220226359/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2378364709/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4789059051/10000000000) := imul_nn (2378364709/5000000000) (4789059051/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (94927097/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15220226359/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2378364709/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4789059051/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (153897/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (154583/131072) := imul_nn (153897/131072) (154583/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1205/1024) (343/131072) (by norm_num) hx3
  have hc3 : (3815029079/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (965842259/2500000000) := cos_encl2 _ (1205/1024) (isub (3815029079/10000000000) (965842259/2500000000) (imul_nn (959798121/2500000000) (3839205631/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4832681/2000000000) (4832681/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1844716577/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9243708003/10000000000) := sin_encl2 _ (1205/1024) (iadd (1844716577/2000000000) (9243708003/10000000000) (imul_nn (1846725927/2000000000) (9233661253/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-40187/40000000) (40187/40000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (219317529/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (557629451/2500000000) := imul_nn (219317529/1000000000) (557629451/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5302432473/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5336858861/10000000000) := imul_nn (5302432473/10000000000) (5336858861/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1738151081/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17450744163/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10059161891/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1265739739/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (390103/262144) := imul_nn (388393/262144) (390103/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3041/2048) (855/262144) (by norm_num) hx4
  have hc4 : (825773349/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445384269/5000000000) := cos_encl2 _ (3041/2048) (isub (825773349/10000000000) (445384269/5000000000) (imul_nn (42913433/500000000) (858273227/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32495311/10000000000) (32495311/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1992049593/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9965899589/10000000000) := sin_encl2 _ (3041/2048) (iadd (1992049593/2000000000) (9965899589/10000000000) (imul_nn (124538091/125000000) (4981550137/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-559863/2000000000) (559863/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (102664179/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (55673047/1250000000) := imul_nn (102664179/2500000000) (55673047/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (99064537/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4982950983/10000000000) := imul_nn (99064537/200000000) (4982950983/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8896083763/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17896128539/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15012388741/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3021773779/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1803167/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1811553/1048576) := imul_nn (1803167/1048576) (1811553/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1765/1024) (4193/1048576) (by norm_num) hx5
  have hc5 : (-195242883/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296577603/2000000000) := cos_encl2 _ (1765/1024) (isub (-195242883/1250000000) (-296577603/2000000000) (imul_py (-761210813/5000000000) (-1522409453/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-19760719/5000000000) (19760719/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2469316351/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2472380003/2500000000) := sin_encl2 _ (1765/1024) (iadd (2469316351/2500000000) (2472380003/2500000000) (imul_nn (4941676599/5000000000) (4941716109/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3043897/5000000000) (3043897/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-139704489/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-659011273/10000000000) := imul_px (-139704489/2000000000) (-659011273/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4389562251/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2211364759/5000000000) := imul_nn (4389562251/10000000000) (2211364759/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (17093645081/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8618558633/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1212621937/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19531598413/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2007549/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2016771/1048576) := imul_nn (2007549/1048576) (2016771/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1965/1024) (4611/1048576) (by norm_num) hx6
  have hc6 : (-3452920031/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1685107779/5000000000) := cos_encl2 _ (1965/1024) (isub (-3452920031/10000000000) (-1685107779/5000000000) (imul_py (-106612009/312500000) (-3411551301/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-41335743/10000000000) (41335743/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9384965159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1883012039/2000000000) := sin_encl2 _ (1965/1024) (iadd (9384965159/10000000000) (1883012039/2000000000) (imul_nn (4699983617/5000000000) (235001453/250000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-600083/400000000) (600083/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1409649163/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-54651517/400000000) := imul_px (-1409649163/10000000000) (-54651517/400000000) hp6 hc6 (by norm_num)
  have hi6 : (1902335971/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (960920873/2500000000) := imul_nn (1902335971/5000000000) (960920873/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (7841997959/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15870829341/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11603311467/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4675056381/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095371/524288) := imul_nn (1090357/524288) (1095371/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4269/2048) (2507/524288) (by norm_num) hx7
  have hc7 : (-4955470497/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4872122067/10000000000) := cos_encl2 _ (4269/2048) (isub (-4955470497/10000000000) (-4872122067/10000000000) (imul_py (-4913824371/10000000000) (-4913768193/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-20823063/5000000000) (20823063/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1085730377/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2183233921/2500000000) := sin_encl2 _ (4269/2048) (iadd (1085730377/1250000000) (2183233921/2500000000) (imul_nn (2177334891/2500000000) (272169973/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5874137/2500000000) (5874137/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1872992503/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1827543813/10000000000) := imul_px (-1872992503/10000000000) (-1827543813/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1629039507/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3300740681/10000000000) := imul_nn (1629039507/5000000000) (3300740681/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2762200683/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1755410691/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6616175487/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13338011293/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (582471/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (585145/262144) := imul_nn (582471/262144) (585145/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4561/2048) (1337/262144) (by norm_num) hx8
  have hc8 : (-3070972243/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-151526207/250000000) := cos_encl2 _ (4561/2048) (isub (-3070972243/5000000000) (-151526207/250000000) (imul_py (-6101536063/10000000000) (-6101456703/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-40408423/10000000000) (40408423/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7891609009/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7953950779/10000000000) := sin_encl2 _ (4561/2048) (iadd (7891609009/10000000000) (7953950779/10000000000) (imul_nn (792272837/1000000000) (3961415709/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-31119361/10000000000) (31119361/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-4241223/19531250) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2125567489/10000000000) := imul_px (-4241223/19531250) (-2125567489/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2767532409/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (703036851/2500000000) := imul_nn (2767532409/10000000000) (703036851/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (11639497239/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11917718039/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29232234357/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2948816999/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2462353/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2473327/1048576) := imul_nn (2462353/1048576) (2473327/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1205/512) (5487/1048576) (by norm_num) hx9
  have hc9 : (-110768759/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7014902921/10000000000) := cos_encl2 _ (1205/512) (isub (-110768759/156250000) (-7014902921/10000000000) (imul_py (-282084001/400000000) (-440750217/625000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-37100551/10000000000) (37100551/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1763246369/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3563443581/5000000000) := sin_encl2 _ (1205/512) (iadd (1763246369/2500000000) (3563443581/5000000000) (imul_nn (7089887783/10000000000) (1417996971/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-36902307/10000000000) (36902307/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1181533993/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-579579083/2500000000) := imul_px (-1181533993/5000000000) (-579579083/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (291362753/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2375630187/10000000000) := imul_nn (291362753/1250000000) (2375630187/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9276429253/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9599401707/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31563136381/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31863800177/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2580427/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2591797/1048576) := imul_nn (2580427/1048576) (2591797/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5051/2048) (5685/1048576) (by norm_num) hx10
  have hc10 : (-7839185811/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3885643851/5000000000) := cos_encl2 _ (5051/2048) (isub (-7839185811/10000000000) (-3885643851/5000000000) (imul_py (-1561058823/2000000000) (-3902589699/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2118231/625000000) (2118231/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (388048827/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3146754037/5000000000) := sin_encl2 _ (5051/2048) (iadd (388048827/625000000) (3146754037/5000000000) (imul_nn (1250219743/2000000000) (6251190591/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-42317483/10000000000) (42317483/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-309871171/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-608872807/2500000000) := imul_px (-309871171/1250000000) (-608872807/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (9729039/50000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (497545731/2500000000) := imul_nn (9729039/50000000) (497545731/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1359491977/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7163910479/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33508944181/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33853983101/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2687215/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2699025/1048576) := imul_nn (2687215/1048576) (2699025/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1315/512) (5905/1048576) (by norm_num) hx11
  have hc11 : (-2108015049/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8370842521/10000000000) := cos_encl2 _ (1315/512) (isub (-2108015049/2500000000) (-8370842521/10000000000) (imul_py (-8401517969/10000000000) (-2100346187/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-30542227/10000000000) (30542227/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (672014317/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (273541297/500000000) := sin_encl2 _ (1315/512) (iadd (672014317/1250000000) (273541297/500000000) (imul_nn (2711713619/5000000000) (2711756619/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-23656351/5000000000) (23656351/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-635590709/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2500372447/10000000000) := imul_px (-635590709/2500000000) (-2500372447/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1605846559/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1649516753/10000000000) := imul_nn (1605846559/10000000000) (1649516753/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4255097049/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (291471127/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1755739537/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17751749927/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2784749/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2797075/1048576) := imul_nn (2784749/1048576) (2797075/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5451/2048) (6163/1048576) (by norm_num) hx12
  have hc12 : (-222430503/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-442139389/500000000) := cos_encl2 _ (5451/2048) (isub (-222430503/250000000) (-442139389/500000000) (imul_py (-1774016111/2000000000) (-1773985469/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5427913/2000000000) (5427913/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (114133147/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (36481823/78125000) := sin_encl2 _ (5451/2048) (iadd (114133147/250000000) (36481823/78125000) (imul_nn (4617459733/10000000000) (4617539491/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-52133853/10000000000) (52133853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2568407761/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-316004169/1250000000) := imul_px (-2568407761/10000000000) (-316004169/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (326291221/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (21062803/156250000) := imul_nn (326291221/2500000000) (21062803/156250000) hp12 hs12 (by norm_num)
  have hS12 : (210836161/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (53387617/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4552494453/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18425759623/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1436983/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1443529/524288) := imul_nn (1436983/524288) (1443529/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2813/1024) (3273/524288) (by norm_num) hx13
  have hc13 : (-4627898879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4603813837/5000000000) := cos_encl2 _ (2813/1024) (isub (-4627898879/5000000000) (-4603813837/5000000000) (imul_py (-4615901331/5000000000) (-923162277/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-2999387/1250000000) (2999387/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3785965919/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (390130453/1000000000) := sin_encl2 _ (2813/1024) (iadd (3785965919/10000000000) (390130453/1000000000) (imul_nn (153743911/400000000) (1921836337/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3601991/625000000) (3601991/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1283548897/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-101131039/400000000) := imul_px (-1283548897/5000000000) (-101131039/400000000) hp13 hc13 (by norm_num)
  have hi13 : (519784629/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (43281111/400000000) := imul_nn (519784629/5000000000) (43281111/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-440204253/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-78554259/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18729762441/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37933547021/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (2957463/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2970473/1048576) := imul_nn (2957463/1048576) (2970473/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5789/2048) (6505/1048576) (by norm_num) hx14
  have hc14 : (-1905477771/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1897754797/2000000000) := cos_encl2 _ (5789/2048) (isub (-1905477771/2000000000) (-1897754797/2000000000) (imul_py (-4754086451/5000000000) (-4753994969/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-19215953/10000000000) (19215953/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (379809737/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (789127071/2500000000) := sin_encl2 _ (5789/2048) (iadd (379809737/1250000000) (789127071/2500000000) (imul_nn (3097463287/10000000000) (3097522893/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-58985391/10000000000) (58985391/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-50926063/200000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-100398861/400000000) := imul_px (-50926063/200000000) (-100398861/400000000) hp14 hc14 (by norm_num)
  have hi14 : (803738503/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (843612779/10000000000) := imul_nn (803738503/10000000000) (843612779/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-428338957/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-145137141/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7652652677/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (193885799/50000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (144003257/1000000000) (428338957/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (20446931371/5000000000) (41624857473/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-356482441/100000000) (-702792027/200000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1671412803/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8198611951/10000000000) := iadd (1671412803/2500000000) (8198611951/10000000000) (iadd (2645868457/625000000) (43338213301/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1839180397/5000000000) (-775576597/2500000000) hT hS14 (by norm_num)
  have f2 := imul_py (-193885799/100000000) (-18982165819/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (5626169521/5000000000) (5905289453/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3493226119/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (503393447/1000000000) := isub (3493226119/10000000000) (503393447/1000000000) (isub (612152201/400000000) (2035784189/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1671412803/2500000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3493226119/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (1/2) (129/256) (687/640) (2241951/8388608) (1671412803/2500000000) (3493226119/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (171/160) ≤ t) (h4 : t ≤ (687/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (687/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (388143/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (390097/524288) := imul_nn (388143/524288) (390097/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (95/128) (977/524288) (by norm_num) hx2
  have hc2 : (3678654897/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3691256587/5000000000) := cos_encl2 _ (95/128) (isub (3678654897/5000000000) (3691256587/5000000000) (imul_nn (1473981017/2000000000) (7369917883/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12595291/10000000000) (12595291/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3372635771/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6772750663/10000000000) := sin_encl2 _ (95/128) (iadd (3372635771/5000000000) (6772750663/10000000000) (imul_nn (3379502617/5000000000) (6759016971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3433423/2500000000) (3433423/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (323394157/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (520611101/1000000000) := imul_nn (323394157/625000000) (520611101/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1185966863/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2388054783/5000000000) := imul_nn (1185966863/2500000000) (2388054783/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (948394157/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1520611101/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1185966863/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2388054783/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (153897/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (154583/131072) := imul_nn (153897/131072) (154583/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1205/1024) (343/131072) (by norm_num) hx3
  have hc3 : (3815029079/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (965842259/2500000000) := cos_encl2 _ (1205/1024) (isub (3815029079/10000000000) (965842259/2500000000) (imul_nn (959798121/2500000000) (3839205631/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4832681/2000000000) (4832681/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1844716577/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9243708003/10000000000) := sin_encl2 _ (1205/1024) (iadd (1844716577/2000000000) (9243708003/10000000000) (imul_nn (1846725927/2000000000) (9233661253/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-40187/40000000) (40187/40000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2183783713/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (277620751/1250000000) := imul_nn (2183783713/10000000000) (277620751/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (527972649/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (664250589/1250000000) := imul_nn (527972649/1000000000) (664250589/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (694323609/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8713538509/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5011796971/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5045057139/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (390103/262144) := imul_nn (388393/262144) (390103/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3041/2048) (855/262144) (by norm_num) hx4
  have hc4 : (825773349/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445384269/5000000000) := cos_encl2 _ (3041/2048) (isub (825773349/10000000000) (445384269/5000000000) (imul_nn (42913433/500000000) (858273227/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32495311/10000000000) (32495311/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1992049593/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9965899589/10000000000) := sin_encl2 _ (3041/2048) (iadd (1992049593/2000000000) (9965899589/10000000000) (imul_nn (124538091/125000000) (4981550137/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-559863/2000000000) (559863/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (81687793/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (442979061/10000000000) := imul_nn (81687793/2000000000) (442979061/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (98529539/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4956040371/10000000000) := imul_nn (98529539/200000000) (4956040371/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1776652919/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17870056079/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3737517723/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15046154649/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (1803167/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1811553/1048576) := imul_nn (1803167/1048576) (1811553/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1765/1024) (4193/1048576) (by norm_num) hx5
  have hc5 : (-195242883/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296577603/2000000000) := cos_encl2 _ (1765/1024) (isub (-195242883/1250000000) (-296577603/2000000000) (imul_py (-761210813/5000000000) (-1522409453/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-19760719/5000000000) (19760719/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2469316351/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2472380003/2500000000) := sin_encl2 _ (1765/1024) (iadd (2469316351/2500000000) (2472380003/2500000000) (imul_nn (4941676599/5000000000) (4941716109/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3043897/5000000000) (3043897/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-86768081/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-654881213/10000000000) := imul_px (-86768081/1250000000) (-654881213/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4362052623/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2197505639/5000000000) := imul_nn (4362052623/10000000000) (2197505639/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8536192271/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8607587433/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3862424703/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19441165927/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (2007549/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2016771/1048576) := imul_nn (2007549/1048576) (2016771/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1965/1024) (4611/1048576) (by norm_num) hx6
  have hc6 : (-3452920031/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1685107779/5000000000) := cos_encl2 _ (1965/1024) (isub (-3452920031/10000000000) (-1685107779/5000000000) (imul_py (-106612009/312500000) (-3411551301/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-41335743/10000000000) (41335743/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9384965159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1883012039/2000000000) := sin_encl2 _ (1965/1024) (iadd (9384965159/10000000000) (1883012039/2000000000) (imul_nn (4699983617/5000000000) (235001453/250000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-600083/400000000) (600083/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-139981741/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-271351711/2000000000) := imul_px (-139981741/1000000000) (-271351711/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3778135717/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3816875299/10000000000) := imul_nn (3778135717/10000000000) (3816875299/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3918141783/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15858416311/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (721570601/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11629020613/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095371/524288) := imul_nn (1090357/524288) (1095371/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4269/2048) (2507/524288) (by norm_num) hx7
  have hc7 : (-4955470497/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4872122067/10000000000) := cos_encl2 _ (4269/2048) (isub (-4955470497/10000000000) (-4872122067/10000000000) (imul_py (-4913824371/10000000000) (-4913768193/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-20823063/5000000000) (20823063/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1085730377/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2183233921/2500000000) := sin_encl2 _ (4269/2048) (iadd (1085730377/1250000000) (2183233921/2500000000) (imul_nn (2177334891/2500000000) (272169973/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5874137/2500000000) (5874137/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-14521949/78125000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-906852519/5000000000) := imul_px (-14521949/78125000) (-906852519/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (808351937/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1637873091/5000000000) := imul_nn (808351937/2500000000) (1637873091/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (690687883/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14044711273/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1316183349/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1658361713/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (582471/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (585145/262144) := imul_nn (582471/262144) (585145/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4561/2048) (1337/262144) (by norm_num) hx8
  have hc8 : (-3070972243/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-151526207/250000000) := cos_encl2 _ (4561/2048) (isub (-3070972243/5000000000) (-151526207/250000000) (imul_py (-6101536063/10000000000) (-6101456703/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-40408423/10000000000) (40408423/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7891609009/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7953950779/10000000000) := sin_encl2 _ (4561/2048) (iadd (7891609009/10000000000) (7953950779/10000000000) (imul_nn (792272837/1000000000) (3961415709/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-31119361/10000000000) (31119361/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1076969529/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2108371559/10000000000) := imul_px (-1076969529/5000000000) (-2108371559/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (549028591/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1394698803/5000000000) := imul_nn (549028591/2000000000) (1394698803/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (5829909301/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5968169857/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5813761987/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14661592507/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (2462353/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2473327/1048576) := imul_nn (2462353/1048576) (2473327/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1205/512) (5487/1048576) (by norm_num) hx9
  have hc9 : (-110768759/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7014902921/10000000000) := cos_encl2 _ (1205/512) (isub (-110768759/156250000) (-7014902921/10000000000) (imul_py (-282084001/400000000) (-440750217/625000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-37100551/10000000000) (37100551/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1763246369/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3563443581/5000000000) := sin_encl2 _ (1205/512) (iadd (1763246369/2500000000) (3563443581/5000000000) (imul_nn (7089887783/10000000000) (1417996971/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-36902307/10000000000) (36902307/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1171436333/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1149251839/5000000000) := imul_px (-1171436333/5000000000) (-1149251839/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2310981811/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2355327507/10000000000) := imul_nn (2310981811/10000000000) (2355327507/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (582309121/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2409459009/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15689895873/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31678512521/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10 : (2580427/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2591797/1048576) := imul_nn (2580427/1048576) (2591797/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5051/2048) (5685/1048576) (by norm_num) hx10
  have hc10 : (-7839185811/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3885643851/5000000000) := cos_encl2 _ (5051/2048) (isub (-7839185811/10000000000) (-3885643851/5000000000) (imul_py (-1561058823/2000000000) (-3902589699/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2118231/625000000) (2118231/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (388048827/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3146754037/5000000000) := sin_encl2 _ (5051/2048) (iadd (388048827/625000000) (3146754037/5000000000) (imul_nn (1250219743/2000000000) (6251190591/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-42317483/10000000000) (42317483/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-307096571/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2413683081/10000000000) := imul_px (-307096571/1250000000) (-2413683081/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1928384431/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (986181369/5000000000) := imul_nn (1928384431/10000000000) (986181369/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (857521671/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1444830591/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33308176177/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33650875259/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp57 rp58 h1 h2
  have hx11 : (2687215/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2699025/1048576) := imul_nn (2687215/1048576) (2699025/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1315/512) (5905/1048576) (by norm_num) hx11
  have hc11 : (-2108015049/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8370842521/10000000000) := cos_encl2 _ (1315/512) (isub (-2108015049/2500000000) (-8370842521/10000000000) (imul_py (-8401517969/10000000000) (-2100346187/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-30542227/10000000000) (30542227/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (672014317/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (273541297/500000000) := sin_encl2 _ (1315/512) (iadd (672014317/1250000000) (273541297/500000000) (imul_nn (2711713619/5000000000) (2711756619/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-23656351/5000000000) (23656351/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1259330347/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2477060921/10000000000) := imul_px (-1259330347/5000000000) (-2477060921/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (99429681/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1634138507/10000000000) := imul_nn (99429681/625000000) (1634138507/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2170756337/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2373546017/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34899051073/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17642506883/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp59 rp60 h1 h2
  have hx12 : (2784749/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2797075/1048576) := imul_nn (2784749/1048576) (2797075/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5451/2048) (6163/1048576) (by norm_num) hx12
  have hc12 : (-222430503/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-442139389/500000000) := cos_encl2 _ (5451/2048) (isub (-222430503/250000000) (-442139389/500000000) (imul_py (-1774016111/2000000000) (-1773985469/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5427913/2000000000) (5427913/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (114133147/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (36481823/78125000) := sin_encl2 _ (5451/2048) (iadd (114133147/250000000) (36481823/78125000) (imul_nn (4617459733/10000000000) (4617539491/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-52133853/10000000000) (52133853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1271798737/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-78237909/312500000) := imul_px (-1271798737/5000000000) (-78237909/312500000) hp12 hc12 (by norm_num)
  have hi12 : (1292557269/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (333749451/2500000000) := imul_nn (1292557269/10000000000) (333749451/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (1123697/6250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1121739473/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (18095804171/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3662001157/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp61 rp62 h1 h2
  have hx13 : (1436983/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1443529/524288) := imul_nn (1436983/524288) (1443529/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2813/1024) (3273/524288) (by norm_num) hx13
  have hc13 : (-4627898879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4603813837/5000000000) := cos_encl2 _ (2813/1024) (isub (-4627898879/5000000000) (-4603813837/5000000000) (imul_py (-4615901331/5000000000) (-923162277/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-2999387/1250000000) (2999387/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3785965919/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (390130453/1000000000) := sin_encl2 _ (2813/1024) (iadd (3785965919/10000000000) (390130453/1000000000) (imul_nn (153743911/400000000) (1921836337/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3601991/625000000) (3601991/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1270752757/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-625767747/2500000000) := imul_px (-1270752757/5000000000) (-625767747/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (128650693/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1071240669/10000000000) := imul_nn (128650693/1250000000) (1071240669/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-371795157/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-129796021/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18610406943/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37691252239/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (63883979/5000000000) (92222627/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (994493621/250000000) (5057400447/1250000000) hT hI13 (by norm_num)
  have e3 := icmul (-16519785841/5000000000) (-8134980711/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1716985279/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (207204281/250000000) := iadd (1716985279/2500000000) (207204281/250000000) (iadd (19953756399/5000000000) (10207023521/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-24943679/312500000) (-138719497/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-9349197333/5000000000) (-9159809667/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (1672459009/1250000000) (13926128697/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3595292909/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (12603209/25000000) := isub (3595292909/10000000000) (12603209/25000000) (isub (8760710803/5000000000) (2302619459/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1716985279/2500000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3595292909/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (129/256) (65/128) (687/640) (575847/2097152) (1716985279/2500000000) (3595292909/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (687/640) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (687/640) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (780047/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (783601/1048576) := imul_nn (780047/1048576) (783601/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1527/2048) (1777/1048576) (by norm_num) hx2
  have hc2 : (733526523/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7358269759/10000000000) := cos_encl2 _ (1527/2048) (isub (733526523/1000000000) (7358269759/10000000000) (imul_nn (7346762219/10000000000) (734677277/1000000000) pt63.1 hd2.1 (by norm_num)) (imul_px (-11496989/10000000000) (11496989/10000000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6771707423/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398309007/5000000000) := sin_encl2 _ (1527/2048) (iadd (6771707423/10000000000) (3398309007/5000000000) (imul_nn (6784157847/10000000000) (678416759/1000000000) pt63.2 hd2.1 (by norm_num)) (imul_px (-1556303/1250000000) (1556303/1250000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5172789811/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (650385459/1250000000) := imul_nn (5172789811/10000000000) (650385459/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (238768593/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (240296791/500000000) := imul_nn (238768593/500000000) (240296791/500000000) hp2 hs2 (by norm_num)
  have hS2 : (15172789811/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1900385459/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (238768593/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (240296791/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1236103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1236103/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (605/512) (2937/1048576) (by norm_num) hx3
  have hc3 : (188407189/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (76399779/200000000) := cos_encl2 _ (605/512) (isub (188407189/500000000) (76399779/200000000) (imul_nn (3794058923/10000000000) (3794073807/10000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-25915143/10000000000) (25915143/10000000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (288801061/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1852584841/2000000000) := sin_encl2 _ (605/512) (iadd (288801061/312500000) (1852584841/2000000000) (imul_nn (9252260931/10000000000) (4626148613/5000000000) pt64.2 hd3.1 (by norm_num)) (imul_px (-10626979/10000000000) (10626979/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (270777747/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2205472293/10000000000) := imul_nn (270777747/1250000000) (2205472293/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (531280963/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (83561771/156250000) := imul_nn (531280963/1000000000) (83561771/156250000) hp3 hs3 (by norm_num)
  have hS3 : (17339011787/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3481711193/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1008818149/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2538472291/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1560095/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1567201/1048576) := imul_nn (1560095/1048576) (1567201/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1527/1024) (3553/1048576) (by norm_num) hx4
  have hc4 : (380616331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (828790823/10000000000) := cos_encl2 _ (1527/1024) (isub (380616331/5000000000) (828790823/10000000000) (imul_nn (39750473/500000000) (31800561/400000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-16888399/5000000000) (16888399/5000000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4982798243/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492760343/2500000000) := sin_encl2 _ (1527/1024) (iadd (4982798243/5000000000) (2492760343/2500000000) (imul_nn (2492072579/2500000000) (4984173771/5000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-269383/1000000000) (269383/1000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (378560661/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (414395511/10000000000) := imul_nn (378560661/10000000000) (414395511/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4955886667/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1595367/3200000) := imul_nn (4955886667/10000000000) (1595367/3200000) hp4 hs4 (by norm_num)
  have hS4 : (553674139/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4455737869/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15044068157/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15139411039/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (56611/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56861/32768) := imul_nn (56611/32768) (56861/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1773/1024) (125/32768) (by norm_num) hx5
  have hc5 : (-409311119/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-780960637/5000000000) := cos_encl2 _ (1773/1024) (isub (-409311119/2500000000) (-780960637/5000000000) (imul_py (-319917739/2000000000) (-319915411/2000000000) pt66.1 hd5.1 (by norm_num)) (imul_px (-37655781/10000000000) (37655781/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1233132879/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (7901871/8000000) := sin_encl2 _ (1773/1024) (iadd (1233132879/1250000000) (7901871/8000000) (imul_nn (9871164979/10000000000) (9871236803/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-6101947/10000000000) (6101947/10000000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-732198273/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-347067249/5000000000) := imul_px (-732198273/10000000000) (-347067249/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4384139387/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (441728189/1000000000) := imul_nn (4384139387/10000000000) (441728189/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (679414967/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8564408489/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2428525943/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19556692929/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1008385/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1012991/524288) := imul_nn (1008385/524288) (1012991/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (987/512) (2303/524288) (by norm_num) hx6
  have hc6 : (-3535226771/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-863219457/2500000000) := cos_encl2 _ (987/512) (isub (-3535226771/10000000000) (-863219457/2500000000) (imul_py (-698813831/2000000000) (-873508861/2500000000) pt67.1 hd6.1 (by norm_num)) (imul_px (-2572351/625000000) (2572351/625000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9354272287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9385058947/10000000000) := sin_encl2 _ (987/512) (iadd (9354272287/10000000000) (9385058947/10000000000) (imul_nn (9369620419/10000000000) (1873942163/2000000000) pt67.2 hd6.1 (by norm_num)) (imul_nx (-3837033/2500000000) (3837033/2500000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-36081269/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1399799271/10000000000) := imul_px (-36081269/250000000) (-1399799271/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3792229029/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (383143553/1000000000) := imul_nn (3792229029/10000000000) (383143553/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (3108424683/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15729017707/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23220436573/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23388128459/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (547511/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (549961/262144) := imul_nn (547511/262144) (549961/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4287/2048) (1225/262144) (by norm_num) hx7
  have hc7 : (-251533863/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-989926211/2000000000) := cos_encl2 _ (4287/2048) (isub (-251533863/500000000) (-989926211/2000000000) (imul_py (-4990181401/10000000000) (-2495063457/5000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-40495859/10000000000) (40495859/10000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4321250817/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2172308633/2500000000) := sin_encl2 _ (4287/2048) (iadd (4321250817/5000000000) (2172308633/2500000000) (imul_nn (8665820773/10000000000) (8665915393/10000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-23319139/10000000000) (23319139/10000000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-950708999/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-928308803/5000000000) := imul_px (-950708999/5000000000) (-928308803/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1620910783/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (410527899/1250000000) := imul_nn (1620910783/5000000000) (410527899/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (13640705417/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13872400101/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26462258139/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26672351651/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2340143/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2350801/1048576) := imul_nn (2340143/1048576) (2350801/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4581/2048) (5329/1048576) (by norm_num) hx8
  have hc8 : (-310928771/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1534643843/2500000000) := cos_encl2 _ (4581/2048) (isub (-310928771/500000000) (-1534643843/2500000000) (imul_py (-1544653823/2500000000) (-12357071/20000000) pt69.1 hd8.1 (by norm_num)) (imul_px (-624377/156250000) (624377/156250000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7831367193/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3947134897/5000000000) := sin_encl2 _ (4581/2048) (iadd (7831367193/10000000000) (3947134897/5000000000) (imul_nn (3931383861/5000000000) (1572573853/2000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-31400529/10000000000) (31400529/10000000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1099299657/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2152755701/10000000000) := imul_px (-1099299657/5000000000) (-2152755701/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2746406023/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2791046981/10000000000) := imul_nn (2746406023/10000000000) (2791046981/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11442106103/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (29299111/25000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14604332081/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3682924829/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2473153/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2484031/1048576) := imul_nn (2473153/1048576) (2484031/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4841/2048) (5439/1048576) (by norm_num) hx9
  have hc9 : (-1432165409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-283517329/400000000) := cos_encl2 _ (4841/2048) (isub (-1432165409/2000000000) (-283517329/400000000) (imul_py (-7124428057/10000000000) (-7124332213/10000000000) pt70.1 hd9.1 (by norm_num)) (imul_px (-9099747/2500000000) (9099747/2500000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1396050553/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3527128239/5000000000) := sin_encl2 _ (4841/2048) (iadd (1396050553/2000000000) (3527128239/5000000000) (imul_nn (350860371/500000000) (7017301823/10000000000) pt70.2 hd9.1 (by norm_num)) (imul_nx (-7390931/2000000000) (7390931/2000000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2386943487/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-4575101/19531250) := imul_px (-2386943487/10000000000) (-4575101/19531250) hp9 hc9 (by norm_num)
  have hi9 : (1153432497/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (587854987/2500000000) := imul_nn (1153432497/5000000000) (587854987/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1131895327/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (586074543/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7878882289/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1590740929/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (323961/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (325383/131072) := imul_nn (323961/131072) (325383/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5073/2048) (711/131072) (by norm_num) hx10
  have hc10 : (-1581089351/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3919212657/5000000000) := cos_encl2 _ (5073/2048) (isub (-1581089351/2000000000) (-3919212657/5000000000) (imul_py (-983999243/1250000000) (-2519001/3200000) pt71.1 hd10.1 (by norm_num)) (imul_px (-33452811/10000000000) (33452811/10000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1224838647/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (248387489/400000000) := sin_encl2 _ (5073/2048) (iadd (1224838647/2000000000) (248387489/400000000) (imul_nn (6166894863/10000000000) (6166985597/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_nx (-10675407/2500000000) (10675407/2500000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-156245183/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2456531893/10000000000) := imul_px (-156245183/625000000) (-2456531893/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (479824563/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1963676431/10000000000) := imul_nn (479824563/2500000000) (1963676431/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (819404961/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1384132159/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (2089676713/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33778495011/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (674745/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (677703/262144) := imul_nn (674745/262144) (677703/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5283/2048) (1479/262144) (by norm_num) hx11
  have hc11 : (-4245980173/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8431695927/10000000000) := cos_encl2 _ (5283/2048) (isub (-4245980173/5000000000) (-8431695927/10000000000) (imul_py (-2115473869/2500000000) (-8461760797/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-3006487/1000000000) (3006487/1000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2640496963/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1344140427/2500000000) := sin_encl2 _ (5283/2048) (iadd (2640496963/5000000000) (1344140427/2500000000) (imul_nn (532873541/1000000000) (5203926/9765625) pt72.2 hd11.1 (by norm_num)) (imul_nx (-11935371/2500000000) (11935371/2500000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1280211709/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-629637343/2500000000) := imul_px (-1280211709/5000000000) (-629637343/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (394358503/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (810547503/5000000000) := imul_nn (394358503/2500000000) (810547503/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (399481627/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4402111423/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1750613071/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35399590017/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2796963/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2809437/1048576) := imul_nn (2796963/1048576) (2809437/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5475/2048) (6237/1048576) (by norm_num) hx12
  have hc12 : (-8950427337/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2224144729/2500000000) := cos_encl2 _ (5475/2048) (isub (-8950427337/10000000000) (-2224144729/2500000000) (imul_py (-1784716411/2000000000) (-4461712099/5000000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-13422641/5000000000) (13422641/5000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2230060327/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2283178309/5000000000) := sin_encl2 _ (5475/2048) (iadd (2230060327/5000000000) (2283178309/5000000000) (imul_nn (1128299679/2500000000) (1128319639/2500000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-26539031/5000000000) (26539031/5000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2583767371/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-254341151/1000000000) := imul_px (-2583767371/10000000000) (-254341151/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (1275088133/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (263638881/2000000000) := imul_nn (1275088133/10000000000) (263638881/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (1411048899/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1858699913/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36287349553/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18358892211/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2886959/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2899665/1048576) := imul_nn (2886959/1048576) (2899665/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5651/2048) (6353/1048576) (by norm_num) hx13
  have hc13 : (-4650318329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9255260083/10000000000) := cos_encl2 _ (5651/2048) (isub (-4650318329/5000000000) (-9255260083/10000000000) (imul_py (-1855606703/2000000000) (-4638931613/5000000000) pt74.1 hd13.1 (by norm_num)) (imul_px (-22603143/10000000000) (22603143/10000000000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1837207483/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1893454477/5000000000) := sin_encl2 _ (5651/2048) (iadd (1837207483/5000000000) (1893454477/5000000000) (imul_nn (3730627723/10000000000) (3730696197/10000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-56212757/10000000000) (56212757/10000000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1289766937/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1270677559/5000000000) := imul_px (-1289766937/5000000000) (-1270677559/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (504469523/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (525150067/5000000000) := imul_nn (504469523/5000000000) (525150067/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-46739399/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-136531041/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37296288599/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9442021139/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (742523/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (745861/262144) := imul_nn (742523/262144) (745861/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2907/1024) (1669/262144) (by norm_num) hx14
  have hc14 : (-9564255793/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9526100979/10000000000) := cos_encl2 _ (2907/1024) (isub (-9564255793/10000000000) (-9526100979/10000000000) (imul_py (-9545275117/10000000000) (-1909016331/2000000000) pt75.1 hd14.1 (by norm_num)) (imul_px (-4745169/2500000000) (4745169/2500000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (146019791/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1521000309/5000000000) := sin_encl2 _ (2907/1024) (iadd (146019791/500000000) (1521000309/5000000000) (imul_nn (2981168007/10000000000) (2981228431/10000000000) pt75.2 hd14.1 (by norm_num)) (imul_nx (-60772187/10000000000) (60772187/10000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2556156259/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1259922633/5000000000) := imul_px (-2556156259/10000000000) (-1259922633/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (772503419/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (406504651/5000000000) := imul_nn (772503419/10000000000) (406504651/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1862320617/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3202500471/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (19034396009/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19290546929/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp77 rp78 h1 h2
  have hx15 : (47621/16384) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (47835/16384) := imul_nn (47621/16384) (47835/16384) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2983/1024) (107/16384) (by norm_num) hx15
  have hc15 : (-9754851143/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1945011207/2000000000) := cos_encl2 _ (2983/1024) (isub (-9754851143/10000000000) (-1945011207/2000000000) (imul_py (-1948011489/2000000000) (-9739849733/10000000000) pt76.1 hd15.1 (by norm_num)) (imul_px (-7396849/5000000000) (7396849/5000000000) pt76.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (275196849/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2328843091/10000000000) := sin_encl2 _ (2983/1024) (iadd (275196849/1250000000) (2328843091/10000000000) (imul_nn (2265184787/10000000000) (283154137/1250000000) pt76.2 hd15.1 (by norm_num)) (imul_nx (-12721999/2000000000) (12721999/2000000000) pt76.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2518693163/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2484575201/10000000000) := imul_px (-2518693163/10000000000) (-2484575201/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (70307797/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (300652521/5000000000) := imul_nn (70307797/1250000000) (300652521/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-6243334397/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-710884459/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (19315627197/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (391823989/100000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (352665337/1250000000) (3121667199/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (20734118569/5000000000) (8448704763/2000000000) hT hI15 (by norm_num)
  have e3 := icmul (-7556079489/2000000000) (-7453725603/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6509162389/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (8096562999/10000000000) := iadd (6509162389/10000000000) (8096562999/10000000000) (iadd (22144779917/5000000000) (22682595507/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6731094897/10000000000) (-6104720291/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-391823989/200000000) (-19164723859/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (210923391/250000000) (901957563/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (853513333/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5049543519/10000000000) := isub (853513333/2500000000) (5049543519/10000000000) (isub (6216814481/5000000000) (13486479159/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6509162389/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (853513333/2500000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (1/2) (129/256) (69/64) (4331861/16777216) (6509162389/10000000000) (853513333/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (687/640) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (687/640) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (780047/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (783601/1048576) := imul_nn (780047/1048576) (783601/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1527/2048) (1777/1048576) (by norm_num) hx2
  have hc2 : (733526523/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7358269759/10000000000) := cos_encl2 _ (1527/2048) (isub (733526523/1000000000) (7358269759/10000000000) (imul_nn (7346762219/10000000000) (734677277/1000000000) pt63.1 hd2.1 (by norm_num)) (imul_px (-11496989/10000000000) (11496989/10000000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6771707423/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398309007/5000000000) := sin_encl2 _ (1527/2048) (iadd (6771707423/10000000000) (3398309007/5000000000) (imul_nn (6784157847/10000000000) (678416759/1000000000) pt63.2 hd2.1 (by norm_num)) (imul_px (-1556303/1250000000) (1556303/1250000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2579401419/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1297253669/2500000000) := imul_nn (2579401419/5000000000) (1297253669/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (952491897/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2396470351/5000000000) := imul_nn (952491897/2000000000) (2396470351/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7579401419/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3797253669/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (952491897/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2396470351/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (1236103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1236103/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (605/512) (2937/1048576) (by norm_num) hx3
  have hc3 : (188407189/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (76399779/200000000) := cos_encl2 _ (605/512) (isub (188407189/500000000) (76399779/200000000) (imul_nn (3794058923/10000000000) (3794073807/10000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-25915143/10000000000) (25915143/10000000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (288801061/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1852584841/2000000000) := sin_encl2 _ (605/512) (iadd (288801061/312500000) (1852584841/2000000000) (imul_nn (9252260931/10000000000) (4626148613/5000000000) pt64.2 hd3.1 (by norm_num)) (imul_px (-10626979/10000000000) (10626979/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1078472909/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2196027749/10000000000) := imul_nn (1078472909/5000000000) (2196027749/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5290059209/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1331262921/2500000000) := imul_nn (5290059209/10000000000) (1331262921/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (1082234291/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (695401697/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5026259347/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5058996193/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (1560095/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1567201/1048576) := imul_nn (1560095/1048576) (1567201/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1527/1024) (3553/1048576) (by norm_num) hx4
  have hc4 : (380616331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (828790823/10000000000) := cos_encl2 _ (1527/1024) (isub (380616331/5000000000) (828790823/10000000000) (imul_nn (39750473/500000000) (31800561/400000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-16888399/5000000000) (16888399/5000000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4982798243/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492760343/2500000000) := sin_encl2 _ (1527/1024) (iadd (4982798243/5000000000) (2492760343/2500000000) (imul_nn (2492072579/2500000000) (4984173771/5000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-269383/1000000000) (269383/1000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (75303249/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (25759847/625000000) := imul_nn (75303249/2000000000) (25759847/625000000) hp4 hc4 (by norm_num)
  have hi4 : (4929122403/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4958597379/10000000000) := imul_nn (4929122403/10000000000) (4958597379/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17692264901/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17797199977/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14981641097/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3015317953/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (56611/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56861/32768) := imul_nn (56611/32768) (56861/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1773/1024) (125/32768) (by norm_num) hx5
  have hc5 : (-409311119/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-780960637/5000000000) := cos_encl2 _ (1773/1024) (isub (-409311119/2500000000) (-780960637/5000000000) (imul_py (-319917739/2000000000) (-319915411/2000000000) pt66.1 hd5.1 (by norm_num)) (imul_px (-37655781/10000000000) (37655781/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1233132879/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (7901871/8000000) := sin_encl2 _ (1773/1024) (iadd (1233132879/1250000000) (7901871/8000000) (imul_nn (9871164979/10000000000) (9871236803/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-6101947/10000000000) (6101947/10000000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-363804711/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-689784319/10000000000) := imul_px (-363804711/5000000000) (-689784319/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (68072871/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (137174931/312500000) := imul_nn (68072871/156250000) (137174931/312500000) hp5 hs5 (by norm_num)
  have hS5 : (16964655479/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8553707829/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19338304841/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19466187557/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (1008385/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1012991/524288) := imul_nn (1008385/524288) (1012991/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (987/512) (2303/524288) (by norm_num) hx6
  have hc6 : (-3535226771/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-863219457/2500000000) := cos_encl2 _ (987/512) (isub (-3535226771/10000000000) (-863219457/2500000000) (imul_py (-698813831/2000000000) (-873508861/2500000000) pt67.1 hd6.1 (by norm_num)) (imul_px (-2572351/625000000) (2572351/625000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9354272287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9385058947/10000000000) := sin_encl2 _ (987/512) (iadd (9354272287/10000000000) (9385058947/10000000000) (imul_nn (9369620419/10000000000) (1873942163/2000000000) pt67.2 hd6.1 (by norm_num)) (imul_nx (-3837033/2500000000) (3837033/2500000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1433184649/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-347509043/2500000000) := imul_px (-1433184649/10000000000) (-347509043/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3765779589/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1902356381/5000000000) := imul_nn (3765779589/10000000000) (1902356381/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1553147083/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7858689743/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2310408443/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23270900319/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (547511/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (549961/262144) := imul_nn (547511/262144) (549961/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4287/2048) (1225/262144) (by norm_num) hx7
  have hc7 : (-251533863/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-989926211/2000000000) := cos_encl2 _ (4287/2048) (isub (-251533863/500000000) (-989926211/2000000000) (imul_py (-4990181401/10000000000) (-2495063457/5000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-40495859/10000000000) (40495859/10000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4321250817/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2172308633/2500000000) := sin_encl2 _ (4287/2048) (iadd (4321250817/5000000000) (2172308633/2500000000) (imul_nn (8665820773/10000000000) (8665915393/10000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-23319139/10000000000) (23319139/10000000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-943509859/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-73702347/400000000) := imul_px (-943509859/5000000000) (-73702347/400000000) hp7 hc7 (by norm_num)
  have hi7 : (1608636703/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (325935377/1000000000) := imul_nn (1608636703/5000000000) (325935377/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1705556389/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13874820811/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6580339459/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26530254089/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (2340143/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2350801/1048576) := imul_nn (2340143/1048576) (2350801/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4581/2048) (5329/1048576) (by norm_num) hx8
  have hc8 : (-310928771/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1534643843/2500000000) := cos_encl2 _ (4581/2048) (isub (-310928771/500000000) (-1534643843/2500000000) (imul_py (-1544653823/2500000000) (-12357071/20000000) pt69.1 hd8.1 (by norm_num)) (imul_px (-624377/156250000) (624377/156250000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7831367193/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3947134897/5000000000) := sin_encl2 _ (4581/2048) (iadd (7831367193/10000000000) (3947134897/5000000000) (imul_nn (3931383861/5000000000) (1572573853/2000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-31400529/10000000000) (31400529/10000000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-272601627/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2135339817/10000000000) := imul_px (-272601627/1250000000) (-2135339817/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2724187483/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2768467881/10000000000) := imul_nn (2724187483/10000000000) (2768467881/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (716477381/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5869740497/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29045545319/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2929872197/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (2473153/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2484031/1048576) := imul_nn (2473153/1048576) (2484031/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4841/2048) (5439/1048576) (by norm_num) hx9
  have hc9 : (-1432165409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-283517329/400000000) := cos_encl2 _ (4841/2048) (isub (-1432165409/2000000000) (-283517329/400000000) (imul_py (-7124428057/10000000000) (-7124332213/10000000000) pt70.1 hd9.1 (by norm_num)) (imul_px (-9099747/2500000000) (9099747/2500000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1396050553/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3527128239/5000000000) := sin_encl2 _ (4841/2048) (iadd (1396050553/2000000000) (3527128239/5000000000) (imul_nn (350860371/500000000) (7017301823/10000000000) pt70.2 hd9.1 (by norm_num)) (imul_nx (-7390931/2000000000) (7390931/2000000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2366544121/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1161216397/5000000000) := imul_px (-2366544121/10000000000) (-1161216397/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (457430041/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1165662087/5000000000) := imul_nn (457430041/2000000000) (1165662087/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (363883759/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (47085241/50000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7833173881/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (494219471/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10 : (323961/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (325383/131072) := imul_nn (323961/131072) (325383/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5073/2048) (711/131072) (by norm_num) hx10
  have hc10 : (-1581089351/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3919212657/5000000000) := cos_encl2 _ (5073/2048) (isub (-1581089351/2000000000) (-3919212657/5000000000) (imul_py (-983999243/1250000000) (-2519001/3200000) pt71.1 hd10.1 (by norm_num)) (imul_px (-33452811/10000000000) (33452811/10000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1224838647/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (248387489/400000000) := sin_encl2 _ (5073/2048) (iadd (1224838647/2000000000) (248387489/400000000) (imul_nn (6166894863/10000000000) (6166985597/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_nx (-10675407/2500000000) (10675407/2500000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-619384627/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1217267671/5000000000) := imul_px (-619384627/2500000000) (-1217267671/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1902112257/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (973046793/5000000000) := imul_nn (1902112257/10000000000) (973046793/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (6619555467/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3491256429/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33234807781/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3357613973/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp57 rp58 h1 h2
  have hx11 : (674745/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (677703/262144) := imul_nn (674745/262144) (677703/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5283/2048) (1479/262144) (by norm_num) hx11
  have hc11 : (-4245980173/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8431695927/10000000000) := cos_encl2 _ (5283/2048) (isub (-4245980173/5000000000) (-8431695927/10000000000) (imul_py (-2115473869/2500000000) (-8461760797/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-3006487/1000000000) (3006487/1000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2640496963/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1344140427/2500000000) := sin_encl2 _ (5283/2048) (iadd (2640496963/5000000000) (1344140427/2500000000) (imul_nn (532873541/1000000000) (5203926/9765625) pt72.2 hd11.1 (by norm_num)) (imul_nx (-11935371/2500000000) (11935371/2500000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2536552899/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2495068379/10000000000) := imul_px (-2536552899/10000000000) (-2495068379/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (781363623/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1605981733/10000000000) := imul_nn (781363623/5000000000) (1605981733/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (510375321/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4487444479/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34797535027/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35182121463/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp59 rp60 h1 h2
  have hx12 : (2796963/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2809437/1048576) := imul_nn (2796963/1048576) (2809437/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5475/2048) (6237/1048576) (by norm_num) hx12
  have hc12 : (-8950427337/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2224144729/2500000000) := cos_encl2 _ (5475/2048) (isub (-8950427337/10000000000) (-2224144729/2500000000) (imul_py (-1784716411/2000000000) (-4461712099/5000000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-13422641/5000000000) (13422641/5000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2230060327/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2283178309/5000000000) := sin_encl2 _ (5475/2048) (iadd (2230060327/5000000000) (2283178309/5000000000) (imul_nn (1128299679/2500000000) (1128319639/2500000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-26539031/5000000000) (26539031/5000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2558808713/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-314855337/1250000000) := imul_px (-2558808713/10000000000) (-314855337/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (631385527/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (32636523/250000000) := imul_nn (631385527/5000000000) (32636523/250000000) hp12 hs12 (by norm_num)
  have hS12 : (304838771/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1968601783/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36060306081/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36487582383/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp61 rp62 h1 h2
  have hx13 : (2886959/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2899665/1048576) := imul_nn (2886959/1048576) (2899665/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5651/2048) (6353/1048576) (by norm_num) hx13
  have hc13 : (-4650318329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9255260083/10000000000) := cos_encl2 _ (5651/2048) (isub (-4650318329/5000000000) (-9255260083/10000000000) (imul_py (-1855606703/2000000000) (-4638931613/5000000000) pt74.1 hd13.1 (by norm_num)) (imul_px (-22603143/10000000000) (22603143/10000000000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1837207483/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1893454477/5000000000) := sin_encl2 _ (5651/2048) (iadd (1837207483/5000000000) (1893454477/5000000000) (imul_nn (3730627723/10000000000) (3730696197/10000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-56212757/10000000000) (56212757/10000000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-510763523/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1258009871/5000000000) := imul_px (-510763523/2000000000) (-1258009871/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (998880691/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1039829331/10000000000) := imul_nn (998880691/10000000000) (1039829331/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-12870297/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-547417959/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9264796693/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18763705857/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (67358069/2500000000) (510789913/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (49725901/12500000) (8091848151/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6639925799/2000000000) (-16354128323/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6850524081/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4130887011/5000000000) := iadd (6850524081/10000000000) (4130887011/5000000000) (iadd (10012538269/2500000000) (10242507667/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1110063117/10000000000) (-117523793/2000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3723422881/2000000000) (-18240068489/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (12985448983/10000000000) (13517781303/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3612224069/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5044046457/10000000000) := isub (3612224069/10000000000) (5044046457/10000000000) (isub (4282501343/2500000000) (225368693/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6850524081/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3612224069/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (129/256) (65/128) (69/64) (575847/2097152) (6850524081/10000000000) (3612224069/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (171/160) ≤ t) (h4 : t ≤ (687/640)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (687/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2 : (388143/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (390097/524288) := imul_nn (388143/524288) (390097/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (95/128) (977/524288) (by norm_num) hx2
  have hc2 : (3678654897/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3691256587/5000000000) := cos_encl2 _ (95/128) (isub (3678654897/5000000000) (3691256587/5000000000) (imul_nn (1473981017/2000000000) (7369917883/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12595291/10000000000) (12595291/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3372635771/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6772750663/10000000000) := sin_encl2 _ (95/128) (iadd (3372635771/5000000000) (6772750663/10000000000) (imul_nn (3379502617/5000000000) (6759016971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3433423/2500000000) (3433423/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2573181257/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (649004243/1250000000) := imul_nn (2573181257/5000000000) (649004243/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4718248053/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4763195203/10000000000) := imul_nn (4718248053/10000000000) (4763195203/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7573181257/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1899004243/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4718248053/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4763195203/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3 : (153897/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (154583/131072) := imul_nn (153897/131072) (154583/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1205/1024) (343/131072) (by norm_num) hx3
  have hc3 : (3815029079/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (965842259/2500000000) := cos_encl2 _ (1205/1024) (isub (3815029079/10000000000) (965842259/2500000000) (imul_nn (959798121/2500000000) (3839205631/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4832681/2000000000) (4832681/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1844716577/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9243708003/10000000000) := sin_encl2 _ (1205/1024) (iadd (1844716577/2000000000) (9243708003/10000000000) (imul_nn (1846725927/2000000000) (9233661253/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-40187/40000000) (40187/40000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2165120623/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2211455431/10000000000) := imul_nn (2165120623/10000000000) (2211455431/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5234604799/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1058249837/2000000000) := imul_nn (5234604799/10000000000) (1058249837/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (17311483137/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (27845583/16000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2488213213/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2513611097/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (390103/262144) := imul_nn (388393/262144) (390103/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3041/2048) (855/262144) (by norm_num) hx4
  have hc4 : (825773349/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445384269/5000000000) := cos_encl2 _ (3041/2048) (isub (825773349/10000000000) (445384269/5000000000) (imul_nn (42913433/500000000) (858273227/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32495311/10000000000) (32495311/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1992049593/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9965899589/10000000000) := sin_encl2 _ (3041/2048) (iadd (1992049593/2000000000) (9965899589/10000000000) (imul_nn (124538091/125000000) (4981550137/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-559863/2000000000) (559863/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (101009811/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (220293377/5000000000) := imul_nn (101009811/2500000000) (220293377/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4873408753/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4929275293/10000000000) := imul_nn (4873408753/10000000000) (4929275293/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17715522381/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17844076129/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2965252321/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14983719681/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5 : (1803167/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1811553/1048576) := imul_nn (1803167/1048576) (1811553/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1765/1024) (4193/1048576) (by norm_num) hx5
  have hc5 : (-195242883/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296577603/2000000000) := cos_encl2 _ (1765/1024) (isub (-195242883/1250000000) (-296577603/2000000000) (imul_py (-761210813/5000000000) (-1522409453/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-19760719/5000000000) (19760719/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2469316351/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2472380003/2500000000) := sin_encl2 _ (1765/1024) (iadd (2469316351/2500000000) (2472380003/2500000000) (imul_nn (4941676599/5000000000) (4941716109/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3043897/5000000000) (3043897/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-86224301/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-10104663/156250000) := imul_px (-86224301/1250000000) (-10104663/156250000) hp5 hc5 (by norm_num)
  have hi5 : (861509701/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4367467519/10000000000) := imul_nn (861509701/2000000000) (4367467519/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17025727973/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17197377697/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1913381011/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3023623/1562500) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6 : (2007549/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2016771/1048576) := imul_nn (2007549/1048576) (2016771/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1965/1024) (4611/1048576) (by norm_num) hx6
  have hc6 : (-3452920031/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1685107779/5000000000) := cos_encl2 _ (1965/1024) (isub (-3452920031/10000000000) (-1685107779/5000000000) (imul_py (-106612009/312500000) (-3411551301/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-41335743/10000000000) (41335743/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9384965159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1883012039/2000000000) := sin_encl2 _ (1965/1024) (iadd (9384965159/10000000000) (1883012039/2000000000) (imul_nn (4699983617/5000000000) (235001453/250000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-600083/400000000) (600083/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-86878387/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1337898889/10000000000) := imul_px (-86878387/625000000) (-1337898889/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (186280881/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (189512699/500000000) := imul_nn (186280881/500000000) (189512699/500000000) hp6 hs6 (by norm_num)
  have hS6 : (15635673781/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1982434851/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2285942773/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1157072059/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095371/524288) := imul_nn (1090357/524288) (1095371/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4269/2048) (2507/524288) (by norm_num) hx7
  have hc7 : (-4955470497/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4872122067/10000000000) := cos_encl2 _ (4269/2048) (isub (-4955470497/10000000000) (-4872122067/10000000000) (imul_py (-4913824371/10000000000) (-4913768193/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-20823063/5000000000) (20823063/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1085730377/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2183233921/2500000000) := sin_encl2 _ (4269/2048) (iadd (1085730377/1250000000) (2183233921/2500000000) (imul_nn (2177334891/2500000000) (272169973/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5874137/2500000000) (5874137/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-368946791/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1786340833/10000000000) := imul_px (-368946791/2000000000) (-1786340833/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (398077979/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1625470577/5000000000) := imul_nn (398077979/1250000000) (1625470577/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6895469913/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (562925519/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13022025781/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13196191167/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8 : (582471/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (585145/262144) := imul_nn (582471/262144) (585145/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4561/2048) (1337/262144) (by norm_num) hx8
  have hc8 : (-3070972243/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-151526207/250000000) := cos_encl2 _ (4561/2048) (isub (-3070972243/5000000000) (-151526207/250000000) (imul_py (-6101536063/10000000000) (-6101456703/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-40408423/10000000000) (40408423/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7891609009/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7953950779/10000000000) := sin_encl2 _ (4561/2048) (iadd (7891609009/10000000000) (7953950779/10000000000) (imul_nn (792272837/1000000000) (3961415709/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-31119361/10000000000) (31119361/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-427302723/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-10371983/50000000) := imul_px (-427302723/2000000000) (-10371983/50000000) hp8 hc8 (by norm_num)
  have hi8 : (2700906863/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2766831281/10000000000) := imul_nn (2700906863/10000000000) (2766831281/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11654426211/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (95989931/80000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1149798337/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5831842723/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9 : (2462353/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2473327/1048576) := imul_nn (2462353/1048576) (2473327/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1205/512) (5487/1048576) (by norm_num) hx9
  have hc9 : (-110768759/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7014902921/10000000000) := cos_encl2 _ (1205/512) (isub (-110768759/156250000) (-7014902921/10000000000) (imul_py (-282084001/400000000) (-440750217/625000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-37100551/10000000000) (37100551/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1763246369/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3563443581/5000000000) := sin_encl2 _ (1205/512) (iadd (1763246369/2500000000) (3563443581/5000000000) (imul_nn (7089887783/10000000000) (1417996971/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-36902307/10000000000) (36902307/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-290356271/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-451876943/2000000000) := imul_px (-290356271/1250000000) (-451876943/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1135825239/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2335198569/10000000000) := imul_nn (1135825239/5000000000) (2335198569/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9331576043/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (486967833/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31016608903/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3936801523/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10 : (2580427/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2591797/1048576) := imul_nn (2580427/1048576) (2591797/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5051/2048) (5685/1048576) (by norm_num) hx10
  have hc10 : (-7839185811/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3885643851/5000000000) := cos_encl2 _ (5051/2048) (isub (-7839185811/10000000000) (-3885643851/5000000000) (imul_py (-1561058823/2000000000) (-3902589699/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2118231/625000000) (2118231/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (388048827/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3146754037/5000000000) := sin_encl2 _ (5051/2048) (iadd (388048827/625000000) (3146754037/5000000000) (imul_nn (1250219743/2000000000) (6251190591/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-42317483/10000000000) (42317483/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1217386941/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1185325907/5000000000) := imul_px (-1217386941/5000000000) (-1185325907/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1894005093/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (488675401/2500000000) := imul_nn (1894005093/10000000000) (488675401/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (6896802161/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3684352423/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8227653499/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8362278447/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11 : (2687215/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2699025/1048576) := imul_nn (2687215/1048576) (2699025/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1315/512) (5905/1048576) (by norm_num) hx11
  have hc11 : (-2108015049/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8370842521/10000000000) := cos_encl2 _ (1315/512) (isub (-2108015049/2500000000) (-8370842521/10000000000) (imul_py (-8401517969/10000000000) (-2100346187/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-30542227/10000000000) (30542227/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (672014317/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (273541297/500000000) := sin_encl2 _ (1315/512) (iadd (672014317/1250000000) (273541297/500000000) (imul_nn (2711713619/5000000000) (2711756619/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-23656351/5000000000) (23656351/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1247589343/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-607772247/2500000000) := imul_px (-1247589343/5000000000) (-607772247/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (780674873/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1618903087/10000000000) := imul_nn (780674873/5000000000) (1618903087/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (176064939/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2468807929/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17235981871/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (56108827/16000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12 : (2784749/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2797075/1048576) := imul_nn (2784749/1048576) (2797075/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5451/2048) (6163/1048576) (by norm_num) hx12
  have hc12 : (-222430503/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-442139389/500000000) := cos_encl2 _ (5451/2048) (isub (-222430503/250000000) (-442139389/500000000) (imul_py (-1774016111/2000000000) (-1773985469/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5427913/2000000000) (5427913/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (114133147/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (36481823/78125000) := sin_encl2 _ (5451/2048) (iadd (114133147/250000000) (36481823/78125000) (imul_nn (4617459733/10000000000) (4617539491/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-52133853/10000000000) (52133853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2519026889/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-613869577/2500000000) := imul_px (-2519026889/10000000000) (-613869577/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (1267706401/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1322102023/10000000000) := imul_nn (1267706401/10000000000) (1322102023/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (941298293/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (49642751/200000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35739670143/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18195059449/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13 : (1436983/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1443529/524288) := imul_nn (1436983/524288) (1443529/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2813/1024) (3273/524288) (by norm_num) hx13
  have hc13 : (-4627898879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4603813837/5000000000) := cos_encl2 _ (2813/1024) (isub (-4627898879/5000000000) (-4603813837/5000000000) (imul_py (-4615901331/5000000000) (-923162277/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-2999387/1250000000) (2999387/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3785965919/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (390130453/1000000000) := sin_encl2 _ (2813/1024) (iadd (3785965919/10000000000) (390130453/1000000000) (imul_nn (153743911/400000000) (1921836337/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3601991/625000000) (3601991/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2516168667/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2453411797/10000000000) := imul_px (-2516168667/10000000000) (-2453411797/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (50439341/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (530280613/5000000000) := imul_nn (50439341/500000000) (530280613/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-633572081/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (28725753/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36748456963/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9362670031/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14 : (2957463/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2970473/1048576) := imul_nn (2957463/1048576) (2970473/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5789/2048) (6505/1048576) (by norm_num) hx14
  have hc14 : (-1905477771/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1897754797/2000000000) := cos_encl2 _ (5789/2048) (isub (-1905477771/2000000000) (-1897754797/2000000000) (imul_py (-4754086451/5000000000) (-4753994969/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-19215953/10000000000) (19215953/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (379809737/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (789127071/2500000000) := sin_encl2 _ (5789/2048) (iadd (379809737/1250000000) (789127071/2500000000) (imul_nn (3097463287/10000000000) (3097522893/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-58985391/10000000000) (58985391/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2494341871/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-486707039/2000000000) := imul_px (-2494341871/10000000000) (-486707039/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (779262201/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (826397547/10000000000) := imul_nn (779262201/10000000000) (826397547/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-97747311/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1202404721/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (9381929791/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38277077671/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp106 rp107 h1 h2
  have hx15 : (1517215/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1524065/524288) := imul_nn (1517215/524288) (1524065/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1485/512) (3425/524288) (by norm_num) hx15
  have hc15 : (-2431530017/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9694703687/10000000000) := cos_encl2 _ (1485/512) (isub (-2431530017/2500000000) (-9694703687/10000000000) (imul_py (-9710515479/10000000000) (-2427577069/2500000000) pt105.1 hd15.1 (by norm_num)) (imul_px (-15604589/10000000000) (15604589/10000000000) pt105.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (2325213749/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (245213589/1000000000) := sin_encl2 _ (1485/512) (iadd (2325213749/10000000000) (245213589/1000000000) (imul_nn (1194324667/5000000000) (477740061/2000000000) pt105.2 hd15.1 (by norm_num)) (imul_nx (-12687117/2000000000) (12687117/2000000000) pt105.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-307337843/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1199726527/5000000000) := imul_px (-307337843/1250000000) (-1199726527/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (287746867/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (619884723/10000000000) := imul_nn (287746867/5000000000) (619884723/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-698327087/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-150133203/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (19051606449/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (19448481197/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp109 rp110 h1 h2
  have hx16 : (388393/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (390103/131072) := imul_nn (388393/131072) (390103/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3041/1024) (855/131072) (by norm_num) hx16
  have hc16 : (-9863829357/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1230163481/1250000000) := cos_encl2 _ (3041/1024) (isub (-9863829357/10000000000) (-1230163481/1250000000) (imul_py (-4926336707/5000000000) (-9852463791/10000000000) pt108.1 hd16.1 (by norm_num)) (imul_px (-11155943/10000000000) (11155943/10000000000) pt108.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (411476441/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1774482737/10000000000) := sin_encl2 _ (3041/1024) (iadd (411476441/2500000000) (1774482737/10000000000) (imul_nn (1710176057/10000000000) (427553111/2500000000) pt108.2 hd16.1 (by norm_num)) (imul_nx (-64270293/10000000000) (64270293/10000000000) pt108.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2413118303/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1178007919/5000000000) := imul_px (-2413118303/10000000000) (-1178007919/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (394030967/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (8682301/200000000) := imul_nn (394030967/10000000000) (8682301/200000000) hp16 hs16 (by norm_num)
  have hS16 : (-7999734999/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3580139167/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7699448773/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (9832769361/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp112 rp113 h1 h2
  have hx17 : (793771/262144) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (797269/262144) := imul_nn (793771/262144) (797269/262144) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6215/2048) (1749/262144) (by norm_num) hx17
  have hc17 : (-995001033/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-993554837/1000000000) := cos_encl2 _ (6215/2048) (isub (-995001033/1000000000) (-993554837/1000000000) (imul_py (-9942890001/10000000000) (-9942668699/10000000000) pt111.1 hd17.1 (by norm_num)) (imul_px (-7120329/10000000000) (7120329/10000000000) pt111.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (200169761/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (566774303/5000000000) := sin_encl2 _ (6215/2048) (iadd (200169761/2000000000) (566774303/5000000000) (imul_nn (266796707/2500000000) (1067210583/10000000000) pt111.2 hd17.1 (by norm_num)) (imul_nx (-66338023/10000000000) (66338023/10000000000) pt111.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2360404803/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-115268673/500000000) := imul_px (-2360404803/10000000000) (-115268673/500000000) hp17 hc17 (by norm_num)
  have hi17 : (116114893/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (134453809/5000000000) := imul_nn (116114893/5000000000) (134453809/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-5180069901/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-4732825897/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (38729473651/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (19799992531/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (4584925087/10000000000) (5099131309/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (10348031241/2500000000) (8501621793/2000000000) hT hI17 (by norm_num)
  have e3 := icmul (-40126881651/10000000000) (-1959567441/500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (14625421/25000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (4207945727/5000000000) := iadd (14625421/25000000) (4207945727/5000000000) (iadd (45977050051/10000000000) (23803620137/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11120962569/10000000000) (-5058207677/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1218163603/625000000) (-18759588799/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (1973953181/5000000000) (2285714753/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (766799181/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (1356573983/2500000000) := isub (766799181/2500000000) (1356573983/2500000000) (isub (763862623/1000000000) (4687101147/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (14625421/25000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (766799181/2500000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (65/128) (33/64) (687/640) (1989999/8388608) (14625421/25000000) (766799181/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (687/640) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (687/640) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2 : (780047/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (783601/1048576) := imul_nn (780047/1048576) (783601/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1527/2048) (1777/1048576) (by norm_num) hx2
  have hc2 : (733526523/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7358269759/10000000000) := cos_encl2 _ (1527/2048) (isub (733526523/1000000000) (7358269759/10000000000) (imul_nn (7346762219/10000000000) (734677277/1000000000) pt63.1 hd2.1 (by norm_num)) (imul_px (-11496989/10000000000) (11496989/10000000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6771707423/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398309007/5000000000) := sin_encl2 _ (1527/2048) (iadd (6771707423/10000000000) (3398309007/5000000000) (imul_nn (6784157847/10000000000) (678416759/1000000000) pt63.2 hd2.1 (by norm_num)) (imul_px (-1556303/1250000000) (1556303/1250000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (641367821/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2587491919/5000000000) := imul_nn (641367821/1250000000) (2587491919/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4736739679/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1194995207/2500000000) := imul_nn (4736739679/10000000000) (1194995207/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1891367821/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7587491919/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4736739679/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1194995207/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3 : (1236103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1236103/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (605/512) (2937/1048576) (by norm_num) hx3
  have hc3 : (188407189/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (76399779/200000000) := cos_encl2 _ (605/512) (isub (188407189/500000000) (76399779/200000000) (imul_nn (3794058923/10000000000) (3794073807/10000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-25915143/10000000000) (25915143/10000000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (288801061/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1852584841/2000000000) := sin_encl2 _ (605/512) (iadd (288801061/312500000) (1852584841/2000000000) (imul_nn (9252260931/10000000000) (4626148613/5000000000) pt64.2 hd3.1 (by norm_num)) (imul_px (-10626979/10000000000) (10626979/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (213851209/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1093311981/5000000000) := imul_nn (213851209/1000000000) (1093311981/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5244849213/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1325562213/2500000000) := imul_nn (5244849213/10000000000) (1325562213/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8634727329/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (86808039/50000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2495397223/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (126027871/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4 : (1560095/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1567201/1048576) := imul_nn (1560095/1048576) (1567201/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1527/1024) (3553/1048576) (by norm_num) hx4
  have hc4 : (380616331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (828790823/10000000000) := cos_encl2 _ (1527/1024) (isub (380616331/5000000000) (828790823/10000000000) (imul_nn (39750473/500000000) (31800561/400000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-16888399/5000000000) (16888399/5000000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4982798243/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492760343/2500000000) := sin_encl2 _ (1527/1024) (iadd (4982798243/5000000000) (2492760343/2500000000) (imul_nn (2492072579/2500000000) (4984173771/5000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-269383/1000000000) (269383/1000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (372460397/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (409931697/10000000000) := imul_nn (372460397/10000000000) (409931697/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4876025709/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4931818491/10000000000) := imul_nn (4876025709/10000000000) (4931818491/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3528383011/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17771539497/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14857614601/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15014048171/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5 : (56611/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56861/32768) := imul_nn (56611/32768) (56861/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1773/1024) (125/32768) (by norm_num) hx5
  have hc5 : (-409311119/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-780960637/5000000000) := cos_encl2 _ (1773/1024) (isub (-409311119/2500000000) (-780960637/5000000000) (imul_py (-319917739/2000000000) (-319915411/2000000000) pt66.1 hd5.1 (by norm_num)) (imul_px (-37655781/10000000000) (37655781/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1233132879/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (7901871/8000000) := sin_encl2 _ (1773/1024) (iadd (1233132879/1250000000) (7901871/8000000) (imul_nn (9871164979/10000000000) (9871236803/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-6101947/10000000000) (6101947/10000000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-723049457/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-681165421/10000000000) := imul_px (-723049457/10000000000) (-681165421/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (53777837/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4362087959/10000000000) := imul_nn (53777837/125000000) (4362087959/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8459432799/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4272593519/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19159841561/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1937613613/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6 : (1008385/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1012991/524288) := imul_nn (1008385/524288) (1012991/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (987/512) (2303/524288) (by norm_num) hx6
  have hc6 : (-3535226771/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-863219457/2500000000) := cos_encl2 _ (987/512) (isub (-3535226771/10000000000) (-863219457/2500000000) (imul_py (-698813831/2000000000) (-873508861/2500000000) pt67.1 hd6.1 (by norm_num)) (imul_px (-2572351/625000000) (2572351/625000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9354272287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9385058947/10000000000) := sin_encl2 _ (987/512) (iadd (9354272287/10000000000) (9385058947/10000000000) (imul_nn (9369620419/10000000000) (1873942163/2000000000) pt67.2 hd6.1 (by norm_num)) (imul_nx (-3837033/2500000000) (3837033/2500000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1423188707/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-137071393/1000000000) := imul_px (-1423188707/10000000000) (-137071393/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3713433249/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (236136017/625000000) := imul_nn (3713433249/10000000000) (236136017/625000000) hp6 hs6 (by norm_num)
  have hS6 : (15495676891/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7859830073/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2287327481/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11577156201/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7 : (547511/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (549961/262144) := imul_nn (547511/262144) (549961/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4287/2048) (1225/262144) (by norm_num) hx7
  have hc7 : (-251533863/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-989926211/2000000000) := cos_encl2 _ (4287/2048) (isub (-251533863/500000000) (-989926211/2000000000) (imul_py (-4990181401/10000000000) (-2495063457/5000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-40495859/10000000000) (40495859/10000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4321250817/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2172308633/2500000000) := sin_encl2 _ (4287/2048) (iadd (4321250817/5000000000) (2172308633/2500000000) (imul_nn (8665820773/10000000000) (8665915393/10000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-23319139/10000000000) (23319139/10000000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-234091323/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1814759141/10000000000) := imul_px (-234091323/1250000000) (-1814759141/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (792183229/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3234672871/10000000000) := imul_nn (792183229/2500000000) (3234672871/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13622946307/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2780980201/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13021003863/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26388985273/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8 : (2340143/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2350801/1048576) := imul_nn (2340143/1048576) (2350801/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4581/2048) (5329/1048576) (by norm_num) hx8
  have hc8 : (-310928771/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1534643843/2500000000) := cos_encl2 _ (4581/2048) (isub (-310928771/500000000) (-1534643843/2500000000) (imul_py (-1544653823/2500000000) (-12357071/20000000) pt69.1 hd8.1 (by norm_num)) (imul_px (-624377/156250000) (624377/156250000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7831367193/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3947134897/5000000000) := sin_encl2 _ (4581/2048) (iadd (7831367193/10000000000) (3947134897/5000000000) (imul_nn (3931383861/5000000000) (1572573853/2000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-31400529/10000000000) (31400529/10000000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1081585081/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2100930283/10000000000) := imul_px (-1081585081/5000000000) (-2100930283/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2680289073/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2746070879/10000000000) := imul_nn (2680289073/10000000000) (2746070879/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2291955229/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5901985361/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28722296799/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3641882019/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9 : (2473153/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2484031/1048576) := imul_nn (2473153/1048576) (2484031/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4841/2048) (5439/1048576) (by norm_num) hx9
  have hc9 : (-1432165409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-283517329/400000000) := cos_encl2 _ (4841/2048) (isub (-1432165409/2000000000) (-283517329/400000000) (imul_py (-7124428057/10000000000) (-7124332213/10000000000) pt70.1 hd9.1 (by norm_num)) (imul_px (-9099747/2500000000) (9099747/2500000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1396050553/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3527128239/5000000000) := sin_encl2 _ (4841/2048) (iadd (1396050553/2000000000) (3527128239/5000000000) (imul_nn (350860371/500000000) (7017301823/10000000000) pt70.2 hd9.1 (by norm_num)) (imul_nx (-7390931/2000000000) (7390931/2000000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-586579831/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2282906573/10000000000) := imul_px (-586579831/2500000000) (-2282906573/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (224822447/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2311400371/10000000000) := imul_nn (224822447/1000000000) (2311400371/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9113456821/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9521064149/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30970521269/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31446456523/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10 : (323961/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (325383/131072) := imul_nn (323961/131072) (325383/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5073/2048) (711/131072) (by norm_num) hx10
  have hc10 : (-1581089351/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3919212657/5000000000) := cos_encl2 _ (5073/2048) (isub (-1581089351/2000000000) (-3919212657/5000000000) (imul_py (-983999243/1250000000) (-2519001/3200000) pt71.1 hd10.1 (by norm_num)) (imul_px (-33452811/10000000000) (33452811/10000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1224838647/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (248387489/400000000) := sin_encl2 _ (5073/2048) (iadd (1224838647/2000000000) (248387489/400000000) (imul_nn (6166894863/10000000000) (6166985597/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_nx (-10675407/2500000000) (10675407/2500000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1227676939/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-14944577/62500000) := imul_px (-1227676939/5000000000) (-14944577/62500000) hp10 hc10 (by norm_num)
  have hi10 : (934100651/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (77146707/400000000) := imul_nn (934100651/5000000000) (77146707/400000000) hp10 hs10 (by norm_num)
  have hS10 : (6658102943/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7129931829/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32838722571/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16687562099/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11 : (674745/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (677703/262144) := imul_nn (674745/262144) (677703/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5283/2048) (1479/262144) (by norm_num) hx11
  have hc11 : (-4245980173/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8431695927/10000000000) := cos_encl2 _ (5283/2048) (isub (-4245980173/5000000000) (-8431695927/10000000000) (imul_py (-2115473869/2500000000) (-8461760797/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-3006487/1000000000) (3006487/1000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2640496963/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1344140427/2500000000) := sin_encl2 _ (5283/2048) (iadd (2640496963/5000000000) (1344140427/2500000000) (imul_nn (532873541/1000000000) (5203926/9765625) pt72.2 hd11.1 (by norm_num)) (imul_nx (-11935371/2500000000) (11935371/2500000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2512904079/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-612190561/2500000000) := imul_px (-2512904079/10000000000) (-612190561/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (153372449/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (198876103/1250000000) := imul_nn (153372449/1000000000) (198876103/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (259074929/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (936233917/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34372447061/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17483066511/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12 : (2796963/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2809437/1048576) := imul_nn (2796963/1048576) (2809437/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5475/2048) (6237/1048576) (by norm_num) hx12
  have hc12 : (-8950427337/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2224144729/2500000000) := cos_encl2 _ (5475/2048) (isub (-8950427337/10000000000) (-2224144729/2500000000) (imul_py (-1784716411/2000000000) (-4461712099/5000000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-13422641/5000000000) (13422641/5000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2230060327/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2283178309/5000000000) := sin_encl2 _ (5475/2048) (iadd (2230060327/5000000000) (2283178309/5000000000) (imul_nn (1128299679/2500000000) (1128319639/2500000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-26539031/5000000000) (26539031/5000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2534091191/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-247041511/1000000000) := imul_px (-2534091191/10000000000) (-247041511/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (1238492859/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (646425229/5000000000) := imul_nn (1238492859/10000000000) (646425229/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1611107673/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (88430179/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (445136749/125000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (906474587/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13 : (2886959/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2899665/1048576) := imul_nn (2886959/1048576) (2899665/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5651/2048) (6353/1048576) (by norm_num) hx13
  have hc13 : (-4650318329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9255260083/10000000000) := cos_encl2 _ (5651/2048) (isub (-4650318329/5000000000) (-9255260083/10000000000) (imul_py (-1855606703/2000000000) (-4638931613/5000000000) pt74.1 hd13.1 (by norm_num)) (imul_px (-22603143/10000000000) (22603143/10000000000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1837207483/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1893454477/5000000000) := sin_encl2 _ (5651/2048) (iadd (1837207483/5000000000) (1893454477/5000000000) (imul_nn (3730627723/10000000000) (3730696197/10000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-56212757/10000000000) (56212757/10000000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-101134321/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-308262957/1250000000) := imul_px (-101134321/400000000) (-308262957/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (122382949/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (257365759/2500000000) := imul_nn (122382949/1250000000) (257365759/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-57328147/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-255349181/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4573750439/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9322111629/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14 : (742523/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (745861/262144) := imul_nn (742523/262144) (745861/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2907/1024) (1669/262144) (by norm_num) hx14
  have hc14 : (-9564255793/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9526100979/10000000000) := cos_encl2 _ (2907/1024) (isub (-9564255793/10000000000) (-9526100979/10000000000) (imul_py (-9545275117/10000000000) (-1909016331/2000000000) pt75.1 hd14.1 (by norm_num)) (imul_px (-4745169/2500000000) (4745169/2500000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (146019791/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1521000309/5000000000) := sin_encl2 _ (2907/1024) (iadd (146019791/500000000) (1521000309/5000000000) (imul_nn (2981168007/10000000000) (2981228431/10000000000) pt75.2 hd14.1 (by norm_num)) (imul_nx (-60772187/10000000000) (60772187/10000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-312999239/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-9772433/40000000) := imul_px (-312999239/1250000000) (-9772433/40000000) hp14 hc14 (by norm_num)
  have hi14 : (748978321/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (796418581/10000000000) := imul_nn (748978321/10000000000) (796418581/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-427655533/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2698457431/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37338981833/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38084865097/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp106 rp107 h1 h2
  have hx15 : (47621/16384) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (47835/16384) := imul_nn (47621/16384) (47835/16384) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2983/1024) (107/16384) (by norm_num) hx15
  have hc15 : (-9754851143/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1945011207/2000000000) := cos_encl2 _ (2983/1024) (isub (-9754851143/10000000000) (-1945011207/2000000000) (imul_py (-1948011489/2000000000) (-9739849733/10000000000) pt76.1 hd15.1 (by norm_num)) (imul_px (-7396849/5000000000) (7396849/5000000000) pt76.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (275196849/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2328843091/10000000000) := sin_encl2 _ (2983/1024) (iadd (275196849/1250000000) (2328843091/10000000000) (imul_nn (2265184787/10000000000) (283154137/1250000000) pt76.2 hd15.1 (by norm_num)) (imul_nx (-12721999/2000000000) (12721999/2000000000) pt76.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2465965781/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2406965303/10000000000) := imul_px (-2465965781/10000000000) (-2406965303/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (108978583/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (588717069/10000000000) := imul_nn (108978583/2000000000) (588717069/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1177442009/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2552711367/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9470968687/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (19336791083/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp109 rp110 h1 h2
  have hx16 : (780193/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (783711/262144) := imul_nn (780193/262144) (783711/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6109/2048) (1759/262144) (by norm_num) hx16
  have hc16 : (-4942483169/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9863537939/10000000000) := cos_encl2 _ (6109/2048) (isub (-4942483169/5000000000) (-9863537939/10000000000) (imul_py (-9874363287/10000000000) (-987414099/1000000000) pt114.1 hd16.1 (by norm_num)) (imul_px (-10603051/10000000000) (10603051/10000000000) pt114.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1513880871/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (823215719/5000000000) := sin_encl2 _ (6109/2048) (iadd (1513880871/10000000000) (823215719/5000000000) (imul_nn (1580138367/10000000000) (790086971/5000000000) pt114.2 hd16.1 (by norm_num)) (imul_nx (-8282187/1250000000) (8282187/1250000000) pt114.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-60457233/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2361337737/10000000000) := imul_px (-60457233/250000000) (-2361337737/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (362424117/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (402788177/10000000000) := imul_nn (362424117/10000000000) (402788177/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1661099873/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-7466760471/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7649259773/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (39076370343/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp112 rp113 h1 h2
  have hx17 : (3188871/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3202937/1048576) := imul_nn (3188871/1048576) (3202937/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3121/1024) (7033/1048576) (by norm_num) hx17
  have hc17 : (-2490593349/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2487398267/2500000000) := cos_encl2 _ (3121/1024) (isub (-2490593349/2500000000) (-2487398267/2500000000) (imul_py (-1991219041/2000000000) (-9955871259/10000000000) pt115.1 hd17.1 (by norm_num)) (imul_px (-6278191/10000000000) (6278191/10000000000) pt115.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (434620061/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (250704013/2500000000) := sin_encl2 _ (3121/1024) (iadd (434620061/5000000000) (250704013/2500000000) (imul_nn (936017559/10000000000) (187207723/2000000000) pt115.2 hd17.1 (by norm_num)) (imul_nx (-66777437/10000000000) (66777437/10000000000) pt115.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-147708603/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2308632291/10000000000) := imul_px (-147708603/625000000) (-2308632291/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (806769/40000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (237894409/10000000000) := imul_nn (806769/40000000) (237894409/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-10668837013/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-4887696381/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (7689598223/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2457141547/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp117 rp118 h1 h2
  have hx18 : (1626639/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1633777/524288) := imul_nn (1626639/524288) (1633777/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (199/64) (3569/524288) (by norm_num) hx18
  have hc18 : (-1999400669/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9992386201/10000000000) := cos_encl2 _ (199/64) (isub (-1999400669/2000000000) (-9992386201/10000000000) (imul_py (-9994810563/10000000000) (-9994578983/10000000000) pt116.1 hd18.1 (by norm_num)) (imul_px (-1096391/5000000000) (1096391/5000000000) pt116.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (496241/19531250) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (390158751/10000000000) := sin_encl2 _ (199/64) (iadd (496241/19531250) (390158751/10000000000) (imul_nn (322113339/10000000000) (80530201/2500000000) pt116.2 hd18.1 (by norm_num)) (imul_nx (-68037947/10000000000) (68037947/10000000000) pt116.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1151853041/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2251225787/10000000000) := imul_px (-1151853041/5000000000) (-2251225787/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (5724169/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (22477013/2500000000) := imul_nn (5724169/1000000000) (22477013/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-2594508619/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-12026618549/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (7701046561/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (9851043201/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (5825393359/10000000000) (1276984711/2000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (41332960839/10000000000) (8496524761/2000000000) hT hI18 (by norm_num)
  have e3 := icmul (-10366677369/2500000000) (-20261032083/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (2845822361/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (4172741597/5000000000) := iadd (2845822361/5000000000) (4172741597/5000000000) (iadd (23579177099/5000000000) (305422171/62500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-559440921/400000000) (-3227455837/2500000000) hT hS18 (by norm_num)
  have f2 := imul_py (-9697120651/5000000000) (-18650972139/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (51517521/500000000) (202293117/1250000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (1523302089/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (2727033767/5000000000) := isub (1523302089/5000000000) (2727033767/5000000000) (isub (2332474557/5000000000) (3242208977/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2845822361/5000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1523302089/5000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (65/128) (33/64) (69/64) (483267/2097152) (2845822361/5000000000) (1523302089/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (171/160) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (687/640) with g2 | g2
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
    rcases le_total t (687/640) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (171/160) ≤ |s.im| → |s.im| ≤ (69/64) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c41
end EM

#print axioms EM.RB_T120_c41.zeta_ne_zero_rect
