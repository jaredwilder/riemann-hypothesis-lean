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

namespace RB_T120_c43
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

theorem pt0 : ((3684958941/5000000000) ≤ Real.cos (95/128) ∧ Real.cos (95/128) ≤ (7369917883/10000000000)) ∧ ((675901697/1000000000) ≤ Real.sin (95/128) ∧ Real.sin (95/128) ≤ (6759016971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((383920563/1000000000) ≤ Real.cos (1205/1024) ∧ Real.cos (1205/1024) ≤ (3839205631/10000000000)) ∧ ((2308415313/2500000000) ≤ Real.sin (1205/1024) ∧ Real.sin (1205/1024) ≤ (9233661253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((429136613/5000000000) ≤ Real.cos (3041/2048) ∧ Real.cos (3041/2048) ≤ (858273227/10000000000)) ∧ ((9963100273/10000000000) ≤ Real.sin (3041/2048) ∧ Real.sin (3041/2048) ≤ (4981550137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-761210813/5000000000) ≤ Real.cos (1765/1024) ∧ Real.cos (1765/1024) ≤ (-12179373/80000000)) ∧ ((9883432217/10000000000) ≤ Real.sin (1765/1024) ∧ Real.sin (1765/1024) ≤ (4941716109/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-106612009/312500000) ≤ Real.cos (1965/1024) ∧ Real.cos (1965/1024) ≤ (-3411584287/10000000000)) ∧ ((9400058119/10000000000) ≤ Real.sin (1965/1024) ∧ Real.sin (1965/1024) ≤ (235001453/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4913824371/10000000000) ≤ Real.cos (4269/2048) ∧ Real.cos (4269/2048) ≤ (-491382437/1000000000)) ∧ ((1741887827/2000000000) ≤ Real.sin (4269/2048) ∧ Real.sin (4269/2048) ≤ (272169973/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6101536063/10000000000) ≤ Real.cos (4561/2048) ∧ Real.cos (4561/2048) ≤ (-3050768031/5000000000)) ∧ ((7922831417/10000000000) ≤ Real.sin (4561/2048) ∧ Real.sin (4561/2048) ≤ (3961415709/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-282084001/400000000) ≤ Real.cos (1205/512) ∧ Real.cos (1205/512) ≤ (-881512503/1250000000)) ∧ ((3544992427/5000000000) ≤ Real.sin (1205/512) ∧ Real.sin (1205/512) ≤ (1417996971/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-1561058823/2000000000) ≤ Real.cos (5051/2048) ∧ Real.cos (5051/2048) ≤ (-3902647057/5000000000)) ∧ ((625119059/1000000000) ≤ Real.sin (5051/2048) ∧ Real.sin (5051/2048) ≤ (6251190591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8401517969/10000000000) ≤ Real.cos (1315/512) ∧ Real.cos (1315/512) ≤ (-525094873/625000000)) ∧ ((5423513237/10000000000) ≤ Real.sin (1315/512) ∧ Real.sin (1315/512) ≤ (2711756619/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1774016111/2000000000) ≤ Real.cos (5451/2048) ∧ Real.cos (5451/2048) ≤ (-4435040277/5000000000)) ∧ ((461753949/1000000000) ≤ Real.sin (5451/2048) ∧ Real.sin (5451/2048) ≤ (4617539491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((7346772769/10000000000) ≤ Real.cos (1527/2048) ∧ Real.cos (1527/2048) ≤ (734677277/1000000000)) ∧ ((6784167589/10000000000) ≤ Real.sin (1527/2048) ∧ Real.sin (1527/2048) ≤ (678416759/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((1897036903/5000000000) ≤ Real.cos (605/512) ∧ Real.cos (605/512) ≤ (3794073807/10000000000)) ∧ ((370091889/400000000) ≤ Real.sin (605/512) ∧ Real.sin (605/512) ≤ (4626148613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((99376753/1250000000) ≤ Real.cos (1527/1024) ∧ Real.cos (1527/1024) ≤ (31800561/400000000)) ∧ ((9968347541/10000000000) ≤ Real.sin (1527/1024) ∧ Real.sin (1527/1024) ≤ (4984173771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-319917739/2000000000) ≤ Real.cos (1773/1024) ∧ Real.cos (1773/1024) ≤ (-799794347/5000000000)) ∧ ((4935618401/5000000000) ≤ Real.sin (1773/1024) ∧ Real.sin (1773/1024) ≤ (9871236803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-698813831/2000000000) ≤ Real.cos (987/512) ∧ Real.cos (987/512) ≤ (-1747034577/5000000000)) ∧ ((4684855407/5000000000) ≤ Real.sin (987/512) ∧ Real.sin (987/512) ≤ (1873942163/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-4990181401/10000000000) ≤ Real.cos (4287/2048) ∧ Real.cos (4287/2048) ≤ (-24950907/50000000)) ∧ ((8462808/9765625) ≤ Real.sin (4287/2048) ∧ Real.sin (4287/2048) ≤ (8665915393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-1544653823/2500000000) ≤ Real.cos (4581/2048) ∧ Real.cos (4581/2048) ≤ (-6178615291/10000000000)) ∧ ((491429329/625000000) ≤ Real.sin (4581/2048) ∧ Real.sin (4581/2048) ≤ (1572573853/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-7124428057/10000000000) ≤ Real.cos (4841/2048) ∧ Real.cos (4841/2048) ≤ (-890553507/1250000000)) ∧ ((3508650911/5000000000) ≤ Real.sin (4841/2048) ∧ Real.sin (4841/2048) ≤ (7017301823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-983999243/1250000000) ≤ Real.cos (5073/2048) ∧ Real.cos (5073/2048) ≤ (-7871993943/10000000000)) ∧ ((1541746399/2500000000) ≤ Real.sin (5073/2048) ∧ Real.sin (5073/2048) ≤ (6166985597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-2115473869/2500000000) ≤ Real.cos (5283/2048) ∧ Real.cos (5283/2048) ≤ (-338475819/400000000)) ∧ ((5328820223/10000000000) ≤ Real.sin (5283/2048) ∧ Real.sin (5283/2048) ≤ (5203926/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-1784716411/2000000000) ≤ Real.cos (5475/2048) ∧ Real.cos (5475/2048) ≤ (-4461791027/5000000000)) ∧ ((902655711/2000000000) ≤ Real.sin (5475/2048) ∧ Real.sin (5475/2048) ≤ (1128319639/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-1855606703/2000000000) ≤ Real.cos (5651/2048) ∧ Real.cos (5651/2048) ≤ (-4639016757/5000000000)) ∧ ((932674049/2500000000) ≤ Real.sin (5651/2048) ∧ Real.sin (5651/2048) ≤ (3730696197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((1839175657/2500000000) ≤ Real.cos (381/512) ∧ Real.cos (381/512) ≤ (7356702629/10000000000)) ∧ ((169334961/250000000) ≤ Real.sin (381/512) ∧ Real.sin (381/512) ≤ (6773398441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((3816651093/10000000000) ≤ Real.cos (2415/2048) ∧ Real.cos (2415/2048) ≤ (1908325547/5000000000)) ∧ ((1848601357/2000000000) ≤ Real.sin (2415/2048) ∧ Real.sin (2415/2048) ≤ (4621503393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((412107357/5000000000) ≤ Real.cos (381/256) ∧ Real.cos (381/256) ≤ (164842943/2000000000)) ∧ ((4982987811/5000000000) ≤ Real.sin (381/256) ∧ Real.sin (381/256) ≤ (9965975623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-156101707/1000000000) ≤ Real.cos (1769/1024) ∧ Real.cos (1769/1024) ≤ (-1561017069/10000000000)) ∧ ((2469352467/2500000000) ≤ Real.sin (1769/1024) ∧ Real.sin (1769/1024) ≤ (9877409869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-1726430031/5000000000) ≤ Real.cos (3939/2048) ∧ Real.cos (3939/2048) ≤ (-3452860061/10000000000)) ∧ ((9384975087/10000000000) ≤ Real.sin (3939/2048) ∧ Real.sin (3939/2048) ≤ (586560943/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-4952050703/10000000000) ≤ Real.cos (2139/1024) ∧ Real.cos (2139/1024) ≤ (-2476025351/5000000000)) ∧ ((33936567/39062500) ≤ Real.sin (2139/1024) ∧ Real.sin (2139/1024) ≤ (8687761153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((-3070074437/5000000000) ≤ Real.cos (4571/2048) ∧ Real.cos (4571/2048) ≤ (-6140148873/10000000000)) ∧ ((493309027/625000000) ≤ Real.sin (4571/2048) ∧ Real.sin (4571/2048) ≤ (7892944433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-7086634887/10000000000) ≤ Real.cos (2415/1024) ∧ Real.cos (2415/1024) ≤ (-3543317443/5000000000)) ∧ ((705546639/1000000000) ≤ Real.sin (2415/1024) ∧ Real.sin (2415/1024) ≤ (7055466391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-3919378549/5000000000) ≤ Real.cos (2531/1024) ∧ Real.cos (2531/1024) ≤ (-7838757097/10000000000)) ∧ ((776147207/1250000000) ≤ Real.sin (2531/1024) ∧ Real.sin (2531/1024) ≤ (6209177657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-8433151963/10000000000) ≤ Real.cos (659/256) ∧ Real.cos (659/256) ≤ (-4216575981/5000000000)) ∧ ((5374192773/10000000000) ≤ Real.sin (659/256) ∧ Real.sin (659/256) ≤ (2687096387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-8896984031/10000000000) ≤ Real.cos (5463/2048) ∧ Real.cos (5463/2048) ≤ (-889698403/1000000000)) ∧ ((2282743697/5000000000) ≤ Real.sin (5463/2048) ∧ Real.sin (5463/2048) ≤ (913097479/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-1157001853/1250000000) ≤ Real.cos (5639/2048) ∧ Real.cos (5639/2048) ≤ (-9256014823/10000000000)) ∧ ((3784995321/10000000000) ≤ Real.sin (5639/2048) ∧ Real.sin (5639/2048) ≤ (1892497661/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-4763821613/5000000000) ≤ Real.cos (2901/1024) ∧ Real.cos (2901/1024) ≤ (-381105729/400000000)) ∧ ((75927657/250000000) ≤ Real.sin (2901/1024) ∧ Real.sin (2901/1024) ≤ (3037106281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-4862741197/5000000000) ≤ Real.cos (5953/2048) ∧ Real.cos (5953/2048) ≤ (-9725482393/10000000000)) ∧ ((116350679/500000000) ≤ Real.sin (5953/2048) ∧ Real.sin (5953/2048) ≤ (2327013581/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-9863330687/10000000000) ≤ Real.cos (6095/2048) ∧ Real.cos (6095/2048) ≤ (-4931665343/5000000000)) ∧ ((65905481/400000000) ≤ Real.sin (6095/2048) ∧ Real.sin (6095/2048) ≤ (823818513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-1989990603/2000000000) ≤ Real.cos (6229/2048) ∧ Real.cos (6229/2048) ≤ (-4974976507/5000000000)) ∧ ((499608601/5000000000) ≤ Real.sin (6229/2048) ∧ Real.sin (6229/2048) ≤ (999217203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((7323541827/10000000000) ≤ Real.cos (767/1024) ∧ Real.cos (767/1024) ≤ (1830885457/2500000000)) ∧ ((6809238951/10000000000) ≤ Real.sin (767/1024) ∧ Real.sin (767/1024) ≤ (851154869/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((1872162181/5000000000) ≤ Real.cos (2431/2048) ∧ Real.cos (2431/2048) ≤ (3744324363/10000000000)) ∧ ((1854508399/2000000000) ≤ Real.sin (2431/2048) ∧ Real.sin (2431/2048) ≤ (2318135499/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((726852979/10000000000) ≤ Real.cos (767/512) ∧ Real.cos (767/512) ≤ (36342649/500000000)) ∧ ((1994709851/2000000000) ≤ Real.sin (767/512) ∧ Real.sin (767/512) ≤ (1246693657/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-835922121/5000000000) ≤ Real.cos (3561/2048) ∧ Real.cos (3561/2048) ≤ (-1671844241/10000000000)) ∧ ((9859256403/10000000000) ≤ Real.sin (3561/2048) ∧ Real.sin (3561/2048) ≤ (2464814101/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-1785861903/5000000000) ≤ Real.cos (3965/2048) ∧ Real.cos (3965/2048) ≤ (-714344761/2000000000)) ∧ ((1868076969/2000000000) ≤ Real.sin (3965/2048) ∧ Real.sin (3965/2048) ≤ (4670192423/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-202814487/400000000) ≤ Real.cos (2153/1024) ∧ Real.cos (2153/1024) ≤ (-2535181087/5000000000)) ∧ ((8619247497/10000000000) ≤ Real.sin (2153/1024) ∧ Real.sin (2153/1024) ≤ (4309623749/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-781888161/1250000000) ≤ Real.cos (4601/2048) ∧ Real.cos (4601/2048) ≤ (-6255105287/10000000000)) ∧ ((1560431451/2000000000) ≤ Real.sin (4601/2048) ∧ Real.sin (4601/2048) ≤ (975269657/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-3598003507/5000000000) ≤ Real.cos (2431/1024) ∧ Real.cos (2431/1024) ≤ (-7196007013/10000000000)) ∧ ((347194049/500000000) ≤ Real.sin (2431/1024) ∧ Real.sin (2431/1024) ≤ (6943880981/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-3968892699/5000000000) ≤ Real.cos (5095/2048) ∧ Real.cos (5095/2048) ≤ (-7937785397/10000000000)) ∧ ((1520517243/2500000000) ≤ Real.sin (5095/2048) ∧ Real.sin (5095/2048) ≤ (6082068973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-8521205751/10000000000) ≤ Real.cos (2653/1024) ∧ Real.cos (2653/1024) ≤ (-34084823/40000000)) ∧ ((2616727563/5000000000) ≤ Real.sin (2653/1024) ∧ Real.sin (2653/1024) ≤ (5233455127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-89758581/100000000) ≤ Real.cos (5499/2048) ∧ Real.cos (5499/2048) ≤ (-8975858099/10000000000)) ∧ ((4408397823/10000000000) ≤ Real.sin (5499/2048) ∧ Real.sin (5499/2048) ≤ (4305076/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-186457637/200000000) ≤ Real.cos (1419/512) ∧ Real.cos (1419/512) ≤ (-9322881849/10000000000)) ∧ ((3617163809/10000000000) ≤ Real.sin (1419/512) ∧ Real.sin (1419/512) ≤ (361716381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((36944669/100000000) ≤ Real.cos (1221/1024) ∧ Real.cos (1221/1024) ≤ (3694466901/10000000000)) ∧ ((4646259633/5000000000) ≤ Real.sin (1221/1024) ∧ Real.sin (1221/1024) ≤ (9292519267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((331765049/5000000000) ≤ Real.cos (3081/2048) ∧ Real.cos (3081/2048) ≤ (663530099/10000000000)) ∧ ((4988981053/5000000000) ≤ Real.sin (3081/2048) ∧ Real.sin (3081/2048) ≤ (9977962107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-1748817879/10000000000) ≤ Real.cos (3577/2048) ∧ Real.cos (3577/2048) ≤ (-874408939/5000000000)) ∧ ((4922947187/5000000000) ≤ Real.sin (3577/2048) ∧ Real.sin (3577/2048) ≤ (15753431/16000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-3649132357/10000000000) ≤ Real.cos (1991/1024) ∧ Real.cos (1991/1024) ≤ (-912283089/2500000000)) ∧ ((9310415299/10000000000) ≤ Real.sin (1991/1024) ∧ Real.sin (1991/1024) ≤ (93104153/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-5150106551/10000000000) ≤ Real.cos (4325/2048) ∧ Real.cos (4325/2048) ≤ (-103002131/200000000)) ∧ ((2142959439/2500000000) ≤ Real.sin (4325/2048) ∧ Real.sin (4325/2048) ≤ (8571837757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-3165499377/5000000000) ≤ Real.cos (4621/2048) ∧ Real.cos (4621/2048) ≤ (-6330998753/10000000000)) ∧ ((7740701181/10000000000) ≤ Real.sin (4621/2048) ∧ Real.sin (4621/2048) ≤ (3870350591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-726682937/1000000000) ≤ Real.cos (4883/2048) ∧ Real.cos (4883/2048) ≤ (-7266829369/10000000000)) ∧ ((3434865023/5000000000) ≤ Real.sin (4883/2048) ∧ Real.sin (4883/2048) ≤ (6869730047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-4001330441/5000000000) ≤ Real.cos (5117/2048) ∧ Real.cos (5117/2048) ≤ (-8002660881/10000000000)) ∧ ((2998225259/5000000000) ≤ Real.sin (5117/2048) ∧ Real.sin (5117/2048) ≤ (5996450519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-8579441313/10000000000) ≤ Real.cos (5329/2048) ∧ Real.cos (5329/2048) ≤ (-268107541/312500000)) ∧ ((642178747/1250000000) ≤ Real.sin (5329/2048) ∧ Real.sin (5329/2048) ≤ (5137429977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-9024799407/10000000000) ≤ Real.cos (2761/1024) ∧ Real.cos (2761/1024) ≤ (-4512399703/5000000000)) ∧ ((86146377/200000000) ≤ Real.sin (2761/1024) ∧ Real.sin (2761/1024) ≤ (4307318851/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-4682314687/5000000000) ≤ Real.cos (1425/512) ∧ Real.cos (1425/512) ≤ (-9364629373/10000000000)) ∧ ((175383271/500000000) ≤ Real.sin (1425/512) ∧ Real.sin (1425/512) ≤ (3507665421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-2404136883/2500000000) ≤ Real.cos (5865/2048) ∧ Real.cos (5865/2048) ≤ (-9616547531/10000000000)) ∧ ((2742628953/10000000000) ≤ Real.sin (5865/2048) ∧ Real.sin (5865/2048) ≤ (1371314477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (171/160) ≤ t) (h4 : t ≤ (687/640)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (687/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (388143/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (390097/524288) := imul_nn (388143/524288) (390097/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (95/128) (977/524288) (by norm_num) hx2
  have hc2 : (3678654897/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3691256587/5000000000) := cos_encl2 _ (95/128) (isub (3678654897/5000000000) (3691256587/5000000000) (imul_nn (1473981017/2000000000) (7369917883/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12595291/10000000000) (12595291/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3372635771/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6772750663/10000000000) := sin_encl2 _ (95/128) (iadd (3372635771/5000000000) (6772750663/10000000000) (imul_nn (3379502617/5000000000) (6759016971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3433423/2500000000) (3433423/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5118568931/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (258199711/500000000) := imul_nn (5118568931/10000000000) (258199711/500000000) hp2 hc2 (by norm_num)
  have hi2 : (1173191639/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2368735717/5000000000) := imul_nn (1173191639/2500000000) (2368735717/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15118568931/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (758199711/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1173191639/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2368735717/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (153897/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (154583/131072) := imul_nn (153897/131072) (154583/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1205/1024) (343/131072) (by norm_num) hx3
  have hc3 : (3815029079/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (965842259/2500000000) := cos_encl2 _ (1205/1024) (isub (3815029079/10000000000) (965842259/2500000000) (imul_nn (959798121/2500000000) (3839205631/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4832681/2000000000) (4832681/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1844716577/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9243708003/10000000000) := sin_encl2 _ (1205/1024) (iadd (1844716577/2000000000) (9243708003/10000000000) (imul_nn (1846725927/2000000000) (9233661253/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-40187/40000000) (40187/40000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2146617163/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1096277931/5000000000) := imul_nn (2146617163/10000000000) (1096277931/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5189869047/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5246029043/10000000000) := imul_nn (5189869047/10000000000) (5246029043/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8632593047/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8678275041/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9882635603/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9983500477/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (390103/262144) := imul_nn (388393/262144) (390103/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3041/2048) (855/262144) (by norm_num) hx4
  have hc4 : (825773349/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445384269/5000000000) := cos_encl2 _ (3041/2048) (isub (825773349/10000000000) (445384269/5000000000) (imul_nn (42913433/500000000) (858273227/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32495311/10000000000) (32495311/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1992049593/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9965899589/10000000000) := sin_encl2 _ (3041/2048) (iadd (1992049593/2000000000) (9965899589/10000000000) (imul_nn (124538091/125000000) (4981550137/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-559863/2000000000) (559863/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (399686923/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (21792037/500000000) := imul_nn (399686923/10000000000) (21792037/500000000) hp4 hc4 (by norm_num)
  have hi4 : (4820912267/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (609522123/1250000000) := imul_nn (4820912267/10000000000) (609522123/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (17664873017/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8896195411/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1470354787/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14859677461/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1803167/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1811553/1048576) := imul_nn (1803167/1048576) (1811553/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1765/1024) (4193/1048576) (by norm_num) hx5
  have hc5 : (-195242883/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296577603/2000000000) := cos_encl2 _ (1765/1024) (isub (-195242883/1250000000) (-296577603/2000000000) (imul_py (-761210813/5000000000) (-1522409453/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-19760719/5000000000) (19760719/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2469316351/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2472380003/2500000000) := sin_encl2 _ (1765/1024) (iadd (2469316351/2500000000) (2472380003/2500000000) (imul_nn (4941676599/5000000000) (4941716109/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3043897/5000000000) (3043897/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-68117539/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-319308957/5000000000) := imul_px (-68117539/1000000000) (-319308957/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4253725549/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4312895779/10000000000) := imul_nn (4253725549/10000000000) (4312895779/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16983697627/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4288443227/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18957273419/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (479314331/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2007549/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2016771/1048576) := imul_nn (2007549/1048576) (2016771/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1965/1024) (4611/1048576) (by norm_num) hx6
  have hc6 : (-3452920031/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1685107779/5000000000) := cos_encl2 _ (1965/1024) (isub (-3452920031/10000000000) (-1685107779/5000000000) (imul_py (-106612009/312500000) (-3411551301/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-41335743/10000000000) (41335743/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9384965159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1883012039/2000000000) := sin_encl2 _ (1965/1024) (iadd (9384965159/10000000000) (1883012039/2000000000) (imul_nn (4699983617/5000000000) (235001453/250000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-600083/400000000) (600083/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1370731713/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-329825293/2500000000) := imul_px (-1370731713/10000000000) (-329825293/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (734765793/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (233597967/625000000) := imul_nn (734765793/2000000000) (233597967/625000000) hp6 hs6 (by norm_num)
  have hS6 : (7806482957/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1979308967/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1414443899/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2863767589/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095371/524288) := imul_nn (1090357/524288) (1095371/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4269/2048) (2507/524288) (by norm_num) hx7
  have hc7 : (-4955470497/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4872122067/10000000000) := cos_encl2 _ (4269/2048) (isub (-4955470497/10000000000) (-4872122067/10000000000) (imul_py (-4913824371/10000000000) (-4913768193/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-20823063/5000000000) (20823063/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1085730377/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2183233921/2500000000) := sin_encl2 _ (4269/2048) (iadd (1085730377/1250000000) (2183233921/2500000000) (imul_nn (2177334891/2500000000) (272169973/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5874137/2500000000) (5874137/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-227112703/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1759389287/10000000000) := imul_px (-227112703/1250000000) (-1759389287/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3136575591/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3201892743/10000000000) := imul_nn (3136575591/10000000000) (3201892743/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1379606429/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14075082449/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1030707119/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5222406691/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (582471/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (585145/262144) := imul_nn (582471/262144) (585145/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4561/2048) (1337/262144) (by norm_num) hx8
  have hc8 : (-3070972243/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-151526207/250000000) := cos_encl2 _ (4561/2048) (isub (-3070972243/5000000000) (-151526207/250000000) (imul_py (-6101536063/10000000000) (-6101456703/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-40408423/10000000000) (40408423/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7891609009/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7953950779/10000000000) := sin_encl2 _ (4561/2048) (iadd (7891609009/10000000000) (7953950779/10000000000) (imul_nn (792272837/1000000000) (3961415709/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-31119361/10000000000) (31119361/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-525521299/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1594507/7812500) := imul_px (-525521299/2500000000) (-1594507/7812500) hp8 hc8 (by norm_num)
  have hi8 : (2657383391/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1361122867/5000000000) := imul_nn (2657383391/10000000000) (1361122867/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (5846989547/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12034113489/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14212530683/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28834279189/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2462353/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2473327/1048576) := imul_nn (2462353/1048576) (2473327/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1205/512) (5487/1048576) (by norm_num) hx9
  have hc9 : (-110768759/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7014902921/10000000000) := cos_encl2 _ (1205/512) (isub (-110768759/156250000) (-7014902921/10000000000) (imul_py (-282084001/400000000) (-440750217/625000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-37100551/10000000000) (37100551/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1763246369/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3563443581/5000000000) := sin_encl2 _ (1205/512) (iadd (1763246369/2500000000) (3563443581/5000000000) (imul_nn (7089887783/10000000000) (1417996971/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-36902307/10000000000) (36902307/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-28541461/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2220931399/10000000000) := imul_px (-28541461/125000000) (-2220931399/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (279123551/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (28693189/125000000) := imul_nn (279123551/1250000000) (28693189/125000000) hp9 hs9 (by norm_num)
  have hS9 : (4705331107/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (981318209/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15329024887/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31129734309/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2580427/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2591797/1048576) := imul_nn (2580427/1048576) (2591797/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5051/2048) (5685/1048576) (by norm_num) hx10
  have hc10 : (-7839185811/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3885643851/5000000000) := cos_encl2 _ (5051/2048) (isub (-7839185811/10000000000) (-3885643851/5000000000) (imul_py (-1561058823/2000000000) (-3902589699/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2118231/625000000) (2118231/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (388048827/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3146754037/5000000000) := sin_encl2 _ (5051/2048) (iadd (388048827/625000000) (3146754037/5000000000) (imul_nn (1250219743/2000000000) (6251190591/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-42317483/10000000000) (42317483/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2391366649/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-465677523/2000000000) := imul_px (-2391366649/10000000000) (-465677523/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (465059649/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1919853117/10000000000) := imul_nn (465059649/2500000000) (1919853117/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1403859113/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (299391779/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3251828837/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16524793713/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2687215/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2699025/1048576) := imul_nn (2687215/1048576) (2699025/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1315/512) (5905/1048576) (by norm_num) hx11
  have hc11 : (-2108015049/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8370842521/10000000000) := cos_encl2 _ (1315/512) (isub (-2108015049/2500000000) (-8370842521/10000000000) (imul_py (-8401517969/10000000000) (-2100346187/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-30542227/10000000000) (30542227/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (672014317/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (273541297/500000000) := sin_encl2 _ (1315/512) (iadd (672014317/1250000000) (273541297/500000000) (imul_nn (2711713619/5000000000) (2711756619/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-23656351/5000000000) (23656351/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-48977411/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-477193949/2000000000) := imul_px (-48977411/200000000) (-477193949/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (153237223/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (158885779/1000000000) := imul_nn (153237223/1000000000) (158885779/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (914085003/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (509882473/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (170253303/50000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1082451413/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2784749/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2797075/1048576) := imul_nn (2784749/1048576) (2797075/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5451/2048) (6163/1048576) (by norm_num) hx12
  have hc12 : (-222430503/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-442139389/500000000) := cos_encl2 _ (5451/2048) (isub (-222430503/250000000) (-442139389/500000000) (imul_py (-1774016111/2000000000) (-1773985469/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5427913/2000000000) (5427913/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (114133147/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (36481823/78125000) := sin_encl2 _ (5451/2048) (iadd (114133147/250000000) (36481823/78125000) (imul_nn (4617459733/10000000000) (4617539491/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-52133853/10000000000) (52133853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2470595813/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1204134533/5000000000) := imul_px (-2470595813/10000000000) (-1204134533/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (248666673/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (25933663/200000000) := imul_nn (248666673/2000000000) (25933663/200000000) hp12 hs12 (by norm_num)
  have hS12 : (1049914601/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (168159729/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7058798793/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17967564183/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-13032379/100000000) (-500349927/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (754409121/200000000) (9643528589/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-7411787439/2500000000) (-3612403599/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (3385034197/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (867418571/1000000000) := iadd (3385034197/5000000000) (867418571/1000000000) (iadd (728344363/200000000) (18786707251/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2244192459/10000000000) (1444071673/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-17406077803/10000000000) (-8409896999/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (746000019/500000000) (77800989/50000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3503788657/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5374220769/10000000000) := isub (3503788657/10000000000) (5374220769/10000000000) (isub (19063986457/10000000000) (20294221149/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3385034197/5000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3503788657/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (33/64) (67/128) (687/640) (4658727/16777216) (3385034197/5000000000) (3503788657/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (687/640) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (687/640) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (780047/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (783601/1048576) := imul_nn (780047/1048576) (783601/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1527/2048) (1777/1048576) (by norm_num) hx2
  have hc2 : (733526523/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7358269759/10000000000) := cos_encl2 _ (1527/2048) (isub (733526523/1000000000) (7358269759/10000000000) (imul_nn (7346762219/10000000000) (734677277/1000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-11496989/10000000000) (11496989/10000000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6771707423/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398309007/5000000000) := sin_encl2 _ (1527/2048) (iadd (6771707423/10000000000) (3398309007/5000000000) (imul_nn (6784157847/10000000000) (678416759/1000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-1556303/1250000000) (1556303/1250000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5103232263/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5147036193/10000000000) := imul_nn (5103232263/10000000000) (5147036193/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4711158317/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (594270801/1250000000) := imul_nn (4711158317/10000000000) (594270801/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (15103232263/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15147036193/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4711158317/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (594270801/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1236103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1236103/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (605/512) (2937/1048576) (by norm_num) hx3
  have hc3 : (188407189/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (76399779/200000000) := cos_encl2 _ (605/512) (isub (188407189/500000000) (76399779/200000000) (imul_nn (3794058923/10000000000) (3794073807/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-25915143/10000000000) (25915143/10000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (288801061/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1852584841/2000000000) := sin_encl2 _ (605/512) (iadd (288801061/312500000) (1852584841/2000000000) (imul_nn (9252260931/10000000000) (4626148613/5000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-10626979/10000000000) (10626979/10000000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2120236031/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2167936609/10000000000) := imul_nn (2120236031/10000000000) (2167936609/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (520002591/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1051386941/2000000000) := imul_nn (520002591/1000000000) (1051386941/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (8611734147/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8657486401/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9911184227/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10011101113/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1560095/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1567201/1048576) := imul_nn (1560095/1048576) (1567201/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1527/1024) (3553/1048576) (by norm_num) hx4
  have hc4 : (380616331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (828790823/10000000000) := cos_encl2 _ (1527/1024) (isub (380616331/5000000000) (828790823/10000000000) (imul_nn (39750473/500000000) (31800561/400000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-16888399/5000000000) (16888399/5000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4982798243/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492760343/2500000000) := sin_encl2 _ (1527/1024) (iadd (4982798243/5000000000) (2492760343/2500000000) (imul_nn (2492072579/2500000000) (4984173771/5000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-269383/1000000000) (269383/1000000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (92112061/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4055159/100000000) := imul_nn (92112061/2500000000) (4055159/100000000) hp4 hc4 (by norm_num)
  have hi4 : (4823501033/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4878692787/10000000000) := imul_nn (4823501033/10000000000) (4878692787/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8795958269/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8860244351/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (736734263/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (148897939/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (56611/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56861/32768) := imul_nn (56611/32768) (56861/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1773/1024) (125/32768) (by norm_num) hx5
  have hc5 : (-409311119/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-780960637/5000000000) := cos_encl2 _ (1773/1024) (isub (-409311119/2500000000) (-780960637/5000000000) (imul_py (-319917739/2000000000) (-319915411/2000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-37655781/10000000000) (37655781/10000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1233132879/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (7901871/8000000) := sin_encl2 _ (1773/1024) (iadd (1233132879/1250000000) (7901871/8000000) (imul_nn (9871164979/10000000000) (9871236803/10000000000) pt36.2 hd5.1 (by norm_num)) (imul_nx (-6101947/10000000000) (6101947/10000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-142802983/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-672654237/10000000000) := imul_px (-142802983/2000000000) (-672654237/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4248470497/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4307583437/10000000000) := imul_nn (4248470497/10000000000) (4307583437/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16877901623/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3409566893/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18983155757/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19197377337/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1008385/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1012991/524288) := imul_nn (1008385/524288) (1012991/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (987/512) (2303/524288) (by norm_num) hx6
  have hc6 : (-3535226771/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-863219457/2500000000) := cos_encl2 _ (987/512) (isub (-3535226771/10000000000) (-863219457/2500000000) (imul_py (-698813831/2000000000) (-873508861/2500000000) pt37.1 hd6.1 (by norm_num)) (imul_px (-2572351/625000000) (2572351/625000000) pt37.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9354272287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9385058947/10000000000) := sin_encl2 _ (987/512) (iadd (9354272287/10000000000) (9385058947/10000000000) (imul_nn (9369620419/10000000000) (1873942163/2000000000) pt37.2 hd6.1 (by norm_num)) (imul_nx (-3837033/2500000000) (3837033/2500000000) pt37.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1403405641/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-67583003/500000000) := imul_px (-1403405641/10000000000) (-67583003/500000000) hp6 hc6 (by norm_num)
  have hi6 : (915453491/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (74513153/200000000) := imul_nn (915453491/2500000000) (74513153/200000000) hp6 hs6 (by norm_num)
  have hS6 : (7737247991/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3139234881/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22644969721/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22923034987/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (547511/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (549961/262144) := imul_nn (547511/262144) (549961/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4287/2048) (1225/262144) (by norm_num) hx7
  have hc7 : (-251533863/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-989926211/2000000000) := cos_encl2 _ (4287/2048) (isub (-251533863/500000000) (-989926211/2000000000) (imul_py (-4990181401/10000000000) (-2495063457/5000000000) pt38.1 hd7.1 (by norm_num)) (imul_px (-40495859/10000000000) (40495859/10000000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4321250817/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2172308633/2500000000) := sin_encl2 _ (4287/2048) (iadd (4321250817/5000000000) (2172308633/2500000000) (imul_nn (8665820773/10000000000) (8665915393/10000000000) pt38.2 hd7.1 (by norm_num)) (imul_nx (-23319139/10000000000) (23319139/10000000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-368895171/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-111711177/625000000) := imul_px (-368895171/2000000000) (-111711177/625000000) hp7 hc7 (by norm_num)
  have hi7 : (3120924431/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1592934953/5000000000) := imul_nn (3120924431/10000000000) (1592934953/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13630020127/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13908795573/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3220736769/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26108904893/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2340143/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2350801/1048576) := imul_nn (2340143/1048576) (2350801/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4581/2048) (5329/1048576) (by norm_num) hx8
  have hc8 : (-310928771/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1534643843/2500000000) := cos_encl2 _ (4581/2048) (isub (-310928771/500000000) (-1534643843/2500000000) (imul_py (-1544653823/2500000000) (-12357071/20000000) pt39.1 hd8.1 (by norm_num)) (imul_px (-624377/156250000) (624377/156250000) pt39.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7831367193/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3947134897/5000000000) := sin_encl2 _ (4581/2048) (iadd (7831367193/10000000000) (3947134897/5000000000) (imul_nn (3931383861/5000000000) (1572573853/2000000000) pt39.2 hd8.1 (by norm_num)) (imul_nx (-31400529/10000000000) (31400529/10000000000) pt39.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2128312191/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2067075069/10000000000) := imul_px (-2128312191/10000000000) (-2067075069/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (527419569/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (84431871/312500000) := imul_nn (527419569/2000000000) (84431871/312500000) hp8 hs8 (by norm_num)
  have hS8 : (359428373/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1480215063/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28402991997/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5762144953/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2473153/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2484031/1048576) := imul_nn (2473153/1048576) (2484031/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4841/2048) (5439/1048576) (by norm_num) hx9
  have hc9 : (-1432165409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-283517329/400000000) := cos_encl2 _ (4841/2048) (isub (-1432165409/2000000000) (-283517329/400000000) (imul_py (-7124428057/10000000000) (-7124332213/10000000000) pt40.1 hd9.1 (by norm_num)) (imul_px (-9099747/2500000000) (9099747/2500000000) pt40.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1396050553/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3527128239/5000000000) := sin_encl2 _ (4841/2048) (iadd (1396050553/2000000000) (3527128239/5000000000) (imul_nn (350860371/500000000) (7017301823/10000000000) pt40.2 hd9.1 (by norm_num)) (imul_nx (-7390931/2000000000) (7390931/2000000000) pt40.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2306386607/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-224405293/1000000000) := imul_px (-2306386607/10000000000) (-224405293/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (441992219/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2272061951/10000000000) := imul_nn (441992219/2000000000) (2272061951/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9195321329/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4798833787/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7653238273/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7770696679/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (323961/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (325383/131072) := imul_nn (323961/131072) (325383/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5073/2048) (711/131072) (by norm_num) hx10
  have hc10 : (-1581089351/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3919212657/5000000000) := cos_encl2 _ (5073/2048) (isub (-1581089351/2000000000) (-3919212657/5000000000) (imul_py (-983999243/1250000000) (-2519001/3200000) pt41.1 hd10.1 (by norm_num)) (imul_px (-33452811/10000000000) (33452811/10000000000) pt41.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1224838647/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (248387489/400000000) := sin_encl2 _ (5073/2048) (iadd (1224838647/2000000000) (248387489/400000000) (imul_nn (6166894863/10000000000) (6166985597/10000000000) pt41.2 hd10.1 (by norm_num)) (imul_nx (-10675407/2500000000) (10675407/2500000000) pt41.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-75361867/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-146781437/625000000) := imul_px (-75361867/312500000) (-146781437/625000000) hp10 hc10 (by norm_num)
  have hi10 : (458723709/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1894283321/10000000000) := imul_nn (458723709/2500000000) (1894283321/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1356748317/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3624582291/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4055980991/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32977070037/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (674745/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (677703/262144) := imul_nn (674745/262144) (677703/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5283/2048) (1479/262144) (by norm_num) hx11
  have hc11 : (-4245980173/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8431695927/10000000000) := cos_encl2 _ (5283/2048) (isub (-4245980173/5000000000) (-8431695927/10000000000) (imul_py (-2115473869/2500000000) (-8461760797/10000000000) pt42.1 hd11.1 (by norm_num)) (imul_px (-3006487/1000000000) (3006487/1000000000) pt42.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2640496963/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1344140427/2500000000) := sin_encl2 _ (5283/2048) (iadd (2640496963/5000000000) (1344140427/2500000000) (imul_nn (532873541/1000000000) (5203926/9765625) pt42.2 hd11.1 (by norm_num)) (imul_nx (-11935371/2500000000) (11935371/2500000000) pt42.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-77070843/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1201657499/5000000000) := imul_px (-77070843/312500000) (-1201657499/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1505259679/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1561481219/10000000000) := imul_nn (1505259679/10000000000) (1561481219/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4317474609/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (302865599/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33953107607/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4317318907/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2796963/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2809437/1048576) := imul_nn (2796963/1048576) (2809437/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5475/2048) (6237/1048576) (by norm_num) hx12
  have hc12 : (-8950427337/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2224144729/2500000000) := cos_encl2 _ (5475/2048) (isub (-8950427337/10000000000) (-2224144729/2500000000) (imul_py (-1784716411/2000000000) (-4461712099/5000000000) pt43.1 hd12.1 (by norm_num)) (imul_px (-13422641/5000000000) (13422641/5000000000) pt43.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2230060327/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2283178309/5000000000) := sin_encl2 _ (5475/2048) (iadd (2230060327/5000000000) (2283178309/5000000000) (imul_nn (1128299679/2500000000) (1128319639/2500000000) pt43.2 hd12.1 (by norm_num)) (imul_nx (-26539031/5000000000) (26539031/5000000000) pt43.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2485370487/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2422918691/10000000000) := imul_px (-2485370487/10000000000) (-2422918691/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (607340743/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1267993979/10000000000) := imul_nn (607340743/5000000000) (1267993979/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (916052061/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2422930893/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35167789093/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7161309047/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp45 rp46 h1 h2
  have hx13 : (2886959/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2899665/1048576) := imul_nn (2886959/1048576) (2899665/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5651/2048) (6353/1048576) (by norm_num) hx13
  have hc13 : (-4650318329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9255260083/10000000000) := cos_encl2 _ (5651/2048) (isub (-4650318329/5000000000) (-9255260083/10000000000) (imul_py (-1855606703/2000000000) (-4638931613/5000000000) pt44.1 hd13.1 (by norm_num)) (imul_px (-22603143/10000000000) (22603143/10000000000) pt44.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1837207483/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1893454477/5000000000) := sin_encl2 _ (5651/2048) (iadd (1837207483/5000000000) (1893454477/5000000000) (imul_nn (3730627723/10000000000) (3730696197/10000000000) pt44.2 hd13.1 (by norm_num)) (imul_nx (-56212757/10000000000) (56212757/10000000000) pt44.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2478197211/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-483435669/2000000000) := imul_px (-2478197211/10000000000) (-483435669/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (479819919/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (504519613/5000000000) := imul_nn (479819919/5000000000) (504519613/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-646093089/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1438137/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36127428931/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36815584461/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-2786391/10000000000) (15647567/500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (38780536993/10000000000) (19845900999/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-32216563743/10000000000) (-6284663697/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6561186859/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8581434853/10000000000) := iadd (6561186859/10000000000) (8581434853/10000000000) (iadd (19388875301/5000000000) (20002376669/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-87071139/1250000000) (3100983/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-4458137181/2500000000) (-17216977849/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (6237658947/5000000000) (6558754969/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3402898799/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1340858199/2500000000) := isub (3402898799/10000000000) (1340858199/2500000000) (isub (16520408737/10000000000) (1783875069/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6561186859/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3402898799/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (33/64) (67/128) (69/64) (2235183/8388608) (6561186859/10000000000) (3402898799/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (171/160) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (388393/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (391895/524288) := imul_nn (388393/524288) (391895/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (381/512) (1751/524288) (by norm_num) hx2
  have hc2 : (7334040023/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1475864841/2000000000) := cos_encl2 _ (381/512) (isub (7334040023/10000000000) (1475864841/2000000000) (imul_nn (7356661599/10000000000) (7356702629/10000000000) pt47.1 hd2.1 (by norm_num)) (imul_px (-2827697/1250000000) (2827697/1250000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6748790987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398984059/5000000000) := sin_encl2 _ (381/512) (iadd (6748790987/10000000000) (3398984059/5000000000) (imul_nn (846670083/1250000000) (6773398441/10000000000) pt47.2 hd2.1 (by norm_num)) (imul_px (-24569677/10000000000) (24569677/10000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1014964827/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2566943411/5000000000) := imul_nn (1014964827/2000000000) (2566943411/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (233492913/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (189177209/400000000) := imul_nn (233492913/500000000) (189177209/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3014964827/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7566943411/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (233492913/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (189177209/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (1230983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1230983/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2415/2048) (5497/1048576) (by norm_num) hx3
  have hc3 : (3768143591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (77302123/200000000) := cos_encl2 _ (2415/2048) (isub (3768143591/10000000000) (77302123/200000000) (imul_nn (3816598647/10000000000) (1908325547/5000000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-3028441/625000000) (3028441/625000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4611435781/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9263014999/10000000000) := sin_encl2 _ (2415/2048) (iadd (4611435781/5000000000) (9263014999/10000000000) (imul_nn (369715191/400000000) (4621503393/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-20008213/10000000000) (20008213/10000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1051057981/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (17398363/80000000) := imul_nn (1051057981/5000000000) (17398363/80000000) hp3 hc3 (by norm_num)
  have hi3 : (5145118561/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1303014807/2500000000) := imul_nn (5145118561/10000000000) (1303014807/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (17176940097/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17308682197/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9814976821/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9941489453/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (391895/262144) := imul_nn (388393/262144) (391895/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (381/256) (1751/262144) (by norm_num) hx4
  have hc4 : (189407061/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445391399/5000000000) := cos_encl2 _ (381/256) (isub (189407061/2500000000) (445391399/5000000000) (imul_nn (824196327/10000000000) (164842943/2000000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-66568083/10000000000) (66568083/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9960247929/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4985740497/5000000000) := sin_encl2 _ (381/256) (iadd (9960247929/10000000000) (4985740497/5000000000) (imul_nn (99657533/100000000) (9965975623/10000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-5505371/10000000000) (5505371/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (362753531/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (431152757/10000000000) := imul_nn (362753531/10000000000) (431152757/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4768981537/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4826352197/10000000000) := imul_nn (4768981537/10000000000) (4826352197/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4384923407/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8869917477/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7291979179/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (295356833/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (225431/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (227433/131072) := imul_nn (225431/131072) (227433/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1769/1024) (1001/131072) (by norm_num) hx5
  have hc5 : (-818225543/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-148553753/1000000000) := cos_encl2 _ (1769/1024) (isub (-818225543/5000000000) (-148553753/1000000000) (imul_py (-156101707/1000000000) (-780485773/5000000000) pt56.1 hd5.1 (by norm_num)) (imul_px (-2357313/312500000) (2357313/312500000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9865200297/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4944665697/5000000000) := sin_encl2 _ (1769/1024) (iadd (9865200297/10000000000) (4944665697/5000000000) (imul_nn (4938560911/5000000000) (9877409869/10000000000) pt56.2 hd5.1 (by norm_num)) (imul_nx (-476861/400000000) (476861/400000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-352375801/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-631765113/10000000000) := imul_px (-352375801/5000000000) (-631765113/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (419544391/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (851784963/2000000000) := imul_nn (419544391/1000000000) (851784963/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (8417471013/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17108069841/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4694850567/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3805353293/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6 : (2007959/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2025577/1048576) := imul_nn (2007959/1048576) (2025577/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3939/2048) (8809/1048576) (by norm_num) hx6
  have hc6 : (-176585123/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3373895819/10000000000) := cos_encl2 _ (3939/2048) (isub (-176585123/500000000) (-3373895819/10000000000) (imul_py (-1726430031/5000000000) (-3452738217/10000000000) pt59.1 hd6.1 (by norm_num)) (imul_px (-39421199/5000000000) (39421199/5000000000) pt59.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9355636721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9413982279/10000000000) := sin_encl2 _ (3939/2048) (iadd (9355636721/10000000000) (9413982279/10000000000) (imul_nn (1173080489/1250000000) (586560943/625000000) pt59.2 hd6.1 (by norm_num)) (imul_nx (-29007191/10000000000) (29007191/10000000000) pt59.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-55300709/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1302382833/10000000000) := imul_px (-55300709/400000000) (-1302382833/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (361143951/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (28790553/78125000) := imul_nn (361143951/1000000000) (28790553/78125000) hp6 hs6 (by norm_num)
  have hS6 : (15452424301/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (493927719/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11195420889/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22711957249/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1099979/524288) := imul_nn (1090357/524288) (1099979/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2139/1024) (4811/524288) (by norm_num) hx7
  have hc7 : (-5031771809/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-974424221/2000000000) := cos_encl2 _ (2139/1024) (isub (-5031771809/10000000000) (-974424221/2000000000) (imul_py (-4952050703/10000000000) (-4951842211/10000000000) pt62.1 hd7.1 (by norm_num)) (imul_px (-39860553/5000000000) (39860553/5000000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1080244263/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (873320243/1000000000) := sin_encl2 _ (2139/1024) (iadd (1080244263/1250000000) (873320243/1000000000) (imul_nn (8687395381/10000000000) (8687761153/10000000000) pt62.2 hd7.1 (by norm_num)) (imul_nx (-45441277/10000000000) (45441277/10000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-227130309/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1732844251/10000000000) := imul_px (-227130309/1250000000) (-1732844251/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3073642909/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3153680321/10000000000) := imul_nn (3073642909/10000000000) (3153680321/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13635381829/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14072842757/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25464484687/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2586563757/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8 : (2329903/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2350801/1048576) := imul_nn (2329903/1048576) (2350801/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4571/2048) (10449/1048576) (by norm_num) hx8
  have hc8 : (-1243760323/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6061191273/10000000000) := cos_encl2 _ (4571/2048) (isub (-1243760323/2000000000) (-6061191273/10000000000) (imul_py (-3070074437/5000000000) (-3069922007/5000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-78652741/10000000000) (78652741/10000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (978920789/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7954130667/10000000000) := sin_encl2 _ (4571/2048) (iadd (978920789/1250000000) (7954130667/10000000000) (imul_nn (3946276273/5000000000) (7892944433/10000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-30593117/5000000000) (30593117/5000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-523522983/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2008127343/10000000000) := imul_px (-523522983/2500000000) (-2008127343/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1297301151/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (669609753/2500000000) := imul_nn (1297301151/5000000000) (669609753/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (11541289897/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6032357707/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28059086989/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14272038291/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (1230983/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1241977/524288) := imul_nn (1230983/524288) (1241977/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2415/1024) (5497/524288) (by norm_num) hx9
  have hc9 : (-895076163/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1753067739/2500000000) := cos_encl2 _ (2415/1024) (isub (-895076163/1250000000) (-1753067739/2500000000) (imul_py (-7086634887/10000000000) (-7086245373/10000000000) pt68.1 hd9.1 (by norm_num)) (imul_px (-73974417/10000000000) (73974417/10000000000) pt68.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6980777381/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (17824419/25000000) := sin_encl2 _ (2415/1024) (iadd (6980777381/10000000000) (17824419/25000000) (imul_nn (705507859/1000000000) (7055466391/10000000000) pt68.2 hd9.1 (by norm_num)) (imul_nx (-74301209/10000000000) (74301209/10000000000) pt68.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-17711441/78125000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-109115667/500000000) := imul_px (-17711441/78125000) (-109115667/500000000) hp9 hc9 (by norm_num)
  have hi9 : (434502423/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1128649949/5000000000) := imul_nn (434502423/2000000000) (1128649949/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (9274225449/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4941201037/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29523046/9765625) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (192508603/62500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp72 rp73 h1 h2
  have hx10 : (322553/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (325383/131072) := imul_nn (322553/131072) (325383/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2531/1024) (1415/131072) (by norm_num) hx10
  have hc10 : (-1581157771/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1942817139/2500000000) := cos_encl2 _ (2531/1024) (isub (-1581157771/2000000000) (-1942817139/2500000000) (imul_py (-3919378549/5000000000) (-7838300313/10000000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-67031757/10000000000) (67031757/10000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3062095899/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6293801691/10000000000) := sin_encl2 _ (2531/1024) (iadd (3062095899/5000000000) (6293801691/10000000000) (imul_nn (776101979/1250000000) (6209177657/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_nx (-42312017/5000000000) (42312017/5000000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1184344209/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-285858869/1250000000) := imul_px (-1184344209/5000000000) (-285858869/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (112636343/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1885713803/10000000000) := imul_nn (112636343/625000000) (1885713803/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6905537031/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3797765561/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (2002111287/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32687090283/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11 : (1343619/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1355645/524288) := imul_nn (1343619/524288) (1355645/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (659/256) (6013/524288) (by norm_num) hx11
  have hc11 : (-339791519/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8370961321/10000000000) := cos_encl2 _ (659/256) (isub (-339791519/400000000) (-8370961321/10000000000) (imul_py (-8433151963/10000000000) (-8432597333/10000000000) pt74.1 hd11.1 (by norm_num)) (imul_px (-15409003/2500000000) (15409003/2500000000) pt74.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2638560227/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1367727911/2500000000) := sin_encl2 _ (659/256) (iadd (2638560227/5000000000) (1367727911/2500000000) (imul_nn (1343459831/2500000000) (2687096387/5000000000) pt74.2 hd11.1 (by norm_num)) (imul_nx (-9671887/1000000000) (9671887/1000000000) pt74.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-302662609/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2341721457/10000000000) := imul_px (-302662609/1250000000) (-2341721457/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (92264987/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (389848551/2500000000) := imul_nn (92264987/625000000) (389848551/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (4484236159/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1050761933/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1047188137/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34246484487/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp78 rp79 h1 h2
  have hx12 : (2784749/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2809363/1048576) := imul_nn (2784749/1048576) (2809363/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5463/2048) (12307/1048576) (by norm_num) hx12
  have hc12 : (-8950568563/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8842786699/10000000000) := cos_encl2 _ (5463/2048) (isub (-8950568563/10000000000) (-8842786699/10000000000) (imul_py (-8896984031/10000000000) (-8896371231/10000000000) pt77.1 hd12.1 (by norm_num)) (imul_px (-13396133/2500000000) (13396133/2500000000) pt77.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (278796887/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4669910139/10000000000) := sin_encl2 _ (5463/2048) (iadd (278796887/625000000) (4669910139/10000000000) (imul_nn (570646617/1250000000) (913097479/2000000000) pt77.2 hd12.1 (by norm_num)) (imul_nx (-13052843/1250000000) (13052843/1250000000) pt77.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-304703131/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2361967151/10000000000) := imul_px (-304703131/1250000000) (-2361967151/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (23829921/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (635908761/5000000000) := imul_nn (23829921/200000000) (635908761/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (2046611111/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1445921257/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17350758217/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35518302009/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp81 rp82 h1 h2
  have hx13 : (1437225/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1449943/524288) := imul_nn (1437225/524288) (1449943/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5639/2048) (6359/524288) (by norm_num) hx13
  have hc13 : (-9301922389/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4604713219/5000000000) := cos_encl2 _ (5639/2048) (isub (-9301922389/10000000000) (-4604713219/5000000000) (imul_py (-1157001853/1250000000) (-9255334003/10000000000) pt80.1 hd13.1 (by norm_num)) (imul_px (-9181513/2000000000) (9181513/2000000000) pt80.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (57382067/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (243578747/625000000) := sin_encl2 _ (5639/2048) (iadd (57382067/156250000) (243578747/625000000) (imul_nn (1892358459/5000000000) (1892497661/5000000000) pt80.2 hd13.1 (by norm_num)) (imul_nx (-11226463/1000000000) (11226463/1000000000) pt80.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1214683911/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-471498119/2000000000) := imul_px (-1214683911/5000000000) (-471498119/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (940098907/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1017840993/10000000000) := imul_nn (940098907/10000000000) (1017840993/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-382756711/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (534351919/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35641615341/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18268071501/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14 : (739375/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (745937/262144) := imul_nn (739375/262144) (745937/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2901/1024) (3281/262144) (by norm_num) hx14
  have hc14 : (-1913131143/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9488884479/10000000000) := cos_encl2 _ (2901/1024) (isub (-1913131143/2000000000) (-9488884479/10000000000) (imul_py (-4763821613/5000000000) (-1190862121/1250000000) pt83.1 hd14.1 (by norm_num)) (imul_px (-38012489/10000000000) (38012489/10000000000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2917620207/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3156354471/10000000000) := sin_encl2 _ (2901/1024) (iadd (2917620207/10000000000) (3156354471/10000000000) (imul_nn (3036868397/10000000000) (3037106281/10000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-11924819/1000000000) (11924819/1000000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2403192813/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-291906909/1250000000) := imul_px (-2403192813/10000000000) (-291906909/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (359019439/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (396487633/5000000000) := imul_nn (359019439/5000000000) (396487633/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-696487381/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1800903353/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36359654219/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9332279567/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp87 rp88 h1 h2
  have hx15 : (47413/16384) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (47835/16384) := imul_nn (47413/16384) (47835/16384) hT hL15 (by norm_num)
  have hd15 := dtrig _ (5953/2048) (211/16384) (by norm_num) hx15
  have hc15 : (-1219431331/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1938941527/2000000000) := cos_encl2 _ (5953/2048) (isub (-1219431331/1250000000) (-1938941527/2000000000) (imul_py (-4862741197/5000000000) (-9724675889/10000000000) pt86.1 hd15.1 (by norm_num)) (imul_px (-14984127/5000000000) (14984127/5000000000) pt86.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (110078589/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2452262409/10000000000) := sin_encl2 _ (5953/2048) (iadd (110078589/500000000) (2452262409/10000000000) (imul_nn (9089143/39062500) (2327013581/10000000000) pt86.2 hd15.1 (by norm_num)) (imul_nx (-31312207/2500000000) (31312207/2500000000) pt86.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2363944883/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-287505387/1250000000) := imul_px (-2363944883/10000000000) (-287505387/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (261158467/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (594233253/10000000000) := imul_nn (261158467/5000000000) (594233253/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5149894407/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4100946449/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36881971153/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (37923351521/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp90 rp91 h1 h2
  have hx16 : (3106879/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3134401/1048576) := imul_nn (3106879/1048576) (3134401/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6095/2048) (13761/1048576) (by norm_num) hx16
  have hc16 : (-77226199/78125000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9840858537/10000000000) := cos_encl2 _ (6095/2048) (isub (-77226199/78125000) (-9840858537/10000000000) (imul_py (-9863330687/10000000000) (-4931240661/5000000000) pt89.1 hd16.1 (by norm_num)) (imul_px (-4324557/2000000000) (4324557/2000000000) pt89.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1518053599/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (222134821/1250000000) := sin_encl2 _ (6095/2048) (iadd (1518053599/10000000000) (222134821/1250000000) (imul_nn (1647495141/10000000000) (823818513/5000000000) pt89.2 hd16.1 (by norm_num)) (imul_nx (-64720771/5000000000) (64720771/5000000000) pt89.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1157879507/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2256025167/10000000000) := imul_px (-1157879507/5000000000) (-2256025167/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (13920603/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (52039771/1250000000) := imul_nn (13920603/400000000) (52039771/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-7465653421/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-198655363/312500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (9307496557/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (38339669689/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp93 rp94 h1 h2
  have hx17 : (793771/262144) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (800853/262144) := imul_nn (793771/262144) (800853/262144) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6229/2048) (3541/262144) (by norm_num) hx17
  have hc17 : (-1992690057/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2483887/2500000) := cos_encl2 _ (6229/2048) (isub (-1992690057/2000000000) (-2483887/2500000) (imul_py (-1989990603/2000000000) (-994904527/1000000000) pt92.1 hd17.1 (by norm_num)) (imul_px (-1349727/1000000000) (1349727/1000000000) pt92.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (432361819/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1133619607/10000000000) := sin_encl2 _ (6229/2048) (iadd (432361819/5000000000) (1133619607/10000000000) (imul_nn (499563021/5000000000) (999217203/10000000000) pt92.2 hd17.1 (by norm_num)) (imul_nx (-33600601/2500000000) (33600601/2500000000) pt92.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2261241167/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2205543041/10000000000) := imul_px (-2261241167/10000000000) (-2205543041/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (191955713/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (6431977/250000000) := imul_nn (191955713/10000000000) (6431977/250000000) hp17 hs17 (by norm_num)
  have hS17 : (-2431723647/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-8562514657/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (37421941941/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (38596948769/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (802735749/2000000000) (4635473203/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (39994700449/10000000000) (1300385481/312500000) hT hI17 (by norm_num)
  have e3 := icmul (-38441099839/10000000000) (-37494231697/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1113455871/2000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (4376788449/5000000000) := iadd (1113455871/2000000000) (4376788449/5000000000) (iadd (22004189597/5000000000) (9249561719/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2621702057/2500000000) (-9151187539/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-9196929199/5000000000) (-4385383821/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (3263247121/10000000000) (109343609/250000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (335122837/1250000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2989711869/5000000000) := isub (335122837/1250000000) (2989711869/5000000000) (isub (440920441/625000000) (9242670859/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1113455871/2000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (335122837/1250000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (67/128) (17/32) (69/64) (1903825/8388608) (1113455871/2000000000) (335122837/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (69/64) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (48975/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (49201/65536) := imul_nn (48975/65536) (49201/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (113/65536) (by norm_num) hx2
  have hc2 : (1827947539/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1833820653/2500000000) := cos_encl2 _ (767/1024) (isub (1827947539/2500000000) (1833820653/2500000000) (imul_nn (366176547/500000000) (1830885457/2500000000) pt95.1 hd2.1 (by norm_num)) (imul_px (-733799/625000000) (733799/625000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3398300631/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6821866519/10000000000) := sin_encl2 _ (767/1024) (iadd (3398300631/5000000000) (6821866519/10000000000) (imul_nn (6809228829/10000000000) (851154869/1250000000) pt95.2 hd2.1 (by norm_num)) (imul_px (-12627567/10000000000) (12627567/10000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5086900371/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2565478457/5000000000) := imul_nn (5086900371/10000000000) (2565478457/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (236423863/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (954365497/2000000000) := imul_nn (236423863/500000000) (954365497/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15086900371/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7565478457/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (236423863/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (954365497/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt96.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2093367143/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2138570453/10000000000) := imul_nn (2093367143/10000000000) (2138570453/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2605982361/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2633937431/5000000000) := imul_nn (2605982361/5000000000) (2633937431/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8590133757/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17269527367/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4970220991/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10039702347/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (48975/32768) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (49201/32768) := imul_nn (48975/32768) (49201/32768) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (113/32768) (by norm_num) hx4
  have hc4 : (21639219/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (761246629/10000000000) := cos_encl2 _ (767/512) (isub (21639219/312500000) (761246629/10000000000) (imul_nn (726848657/10000000000) (36342649/500000000) pt97.1 hd4.1 (by norm_num)) (imul_px (-34393649/10000000000) (34393649/10000000000) pt97.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (623186463/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9976055799/10000000000) := sin_encl2 _ (767/512) (iadd (623186463/625000000) (9976055799/10000000000) (imul_nn (9973489951/10000000000) (1246693657/1250000000) pt97.2 hd4.1 (by norm_num)) (imul_px (-2506543/10000000000) (2506543/10000000000) pt97.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (41894851/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (372467459/10000000000) := imul_nn (41894851/1250000000) (372467459/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (965221677/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4881146277/10000000000) := imul_nn (965221677/2000000000) (4881146277/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8757713161/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8820997413/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14766550367/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (932553039/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (909545/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (909545/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3561/2048) (2071/524288) (by norm_num) hx5
  have hc5 : (-1710789479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-40822149/250000000) := cos_encl2 _ (3561/2048) (isub (-1710789479/10000000000) (-40822149/250000000) (imul_py (-835922121/5000000000) (-1671831197/10000000000) pt98.1 hd5.1 (by norm_num)) (imul_px (-38945237/10000000000) (38945237/10000000000) pt98.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9852575499/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2466465097/2500000000) := sin_encl2 _ (3561/2048) (iadd (9852575499/10000000000) (2466465097/2500000000) (imul_nn (9859179483/10000000000) (2464814101/2500000000) pt98.2 hd5.1 (by norm_num)) (imul_nx (-412749/625000000) (412749/625000000) pt98.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-746088457/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-703215763/10000000000) := imul_px (-746088457/10000000000) (-703215763/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4243092639/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (860515527/2000000000) := imul_nn (4243092639/10000000000) (860515527/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (3353867573/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16938779063/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9504821503/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19223426259/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (253197/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (254323/131072) := imul_nn (253197/131072) (254323/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3965/2048) (563/131072) (by norm_num) hx6
  have hc6 : (-180592201/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3531570641/10000000000) := cos_encl2 _ (3965/2048) (isub (-180592201/500000000) (-3531570641/10000000000) (imul_py (-1785861903/5000000000) (-714338171/2000000000) pt99.1 hd6.1 (by norm_num)) (imul_px (-20060107/5000000000) (20060107/5000000000) pt99.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4662478439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9355726647/10000000000) := sin_encl2 _ (3965/2048) (iadd (4662478439/5000000000) (9355726647/10000000000) (imul_nn (9340298679/10000000000) (4670192423/5000000000) pt99.2 hd6.1 (by norm_num)) (imul_nx (-15341801/10000000000) (15341801/10000000000) pt99.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-179227621/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1382465069/10000000000) := imul_px (-179227621/1250000000) (-1382465069/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (456292273/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1857006693/5000000000) := imul_nn (456292273/1250000000) (1857006693/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15335516897/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7778156997/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2265998119/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4587487929/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2199843/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209501/1048576) := imul_nn (2199843/1048576) (2209501/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2153/1024) (4829/1048576) (by norm_num) hx7
  have hc7 : (-2555028169/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5030614243/10000000000) := cos_encl2 _ (2153/1024) (isub (-2555028169/5000000000) (-5030614243/10000000000) (imul_py (-202814487/400000000) (-2535154203/5000000000) pt100.1 hd7.1 (by norm_num)) (imul_px (-39694163/10000000000) (39694163/10000000000) pt100.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (859580559/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8642598003/10000000000) := sin_encl2 _ (2153/1024) (iadd (859580559/1000000000) (8642598003/10000000000) (imul_nn (1723831219/2000000000) (4309623749/5000000000) pt100.2 hd7.1 (by norm_num)) (imul_nx (-4670101/2000000000) (4670101/2000000000) pt100.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1873579847/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1816622959/10000000000) := imul_px (-1873579847/10000000000) (-1816622959/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (97001933/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1584385413/5000000000) := imul_nn (97001933/312500000) (1584385413/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (269238741/200000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2747938207/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12882021523/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26106210471/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1175201/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175201/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4601/2048) (2655/524288) (by norm_num) hx8
  have hc8 : (-786826937/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-49724119/80000000) := cos_encl2 _ (4601/2048) (isub (-786826937/1250000000) (-49724119/80000000) (imul_py (-781888161/1250000000) (-6255025083/10000000000) pt101.1 hd8.1 (by norm_num)) (imul_px (-617347/156250000) (617347/156250000) pt101.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3885190647/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (979229147/1250000000) := sin_encl2 _ (4601/2048) (iadd (3885190647/5000000000) (979229147/1250000000) (imul_nn (3901028607/5000000000) (975269657/1250000000) pt101.2 hd8.1 (by norm_num)) (imul_nx (-395949/125000000) (395949/125000000) pt101.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-430867393/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-523245829/2500000000) := imul_px (-430867393/2000000000) (-523245829/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2616561739/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2681135393/10000000000) := imul_nn (2616561739/10000000000) (2681135393/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2261520017/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11646707719/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5676120957/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3598418233/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1241967/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1241967/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2431/1024) (2705/524288) (by norm_num) hx9
  have hc9 : (-3615916561/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7160085129/10000000000) := cos_encl2 _ (2431/1024) (isub (-3615916561/5000000000) (-7160085129/10000000000) (imul_py (-3598003507/5000000000) (-7195911237/10000000000) pt102.1 hd9.1 (by norm_num)) (imul_px (-8956527/2500000000) (8956527/2500000000) pt102.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3453330819/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3490503951/5000000000) := sin_encl2 _ (2431/1024) (iadd (3453330819/5000000000) (3490503951/5000000000) (imul_nn (6943788559/10000000000) (6943880981/10000000000) pt102.2 hd9.1 (by norm_num)) (imul_nx (-37126921/10000000000) (37126921/10000000000) pt102.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-582314129/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1133448179/5000000000) := imul_px (-582314129/2500000000) (-1133448179/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1093331003/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2248469769/10000000000) := imul_nn (1093331003/5000000000) (2248469769/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8978343569/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9379811361/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30567266791/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31035815633/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2602899/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2602899/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5095/2048) (5741/1048576) (by norm_num) hx10
  have hc10 : (-1594216999/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1976091707/2500000000) := cos_encl2 _ (5095/2048) (isub (-1594216999/2000000000) (-1976091707/2500000000) (imul_py (-3968892699/5000000000) (-317506657/400000000) pt103.1 hd10.1 (by norm_num)) (imul_px (-33299597/10000000000) (33299597/10000000000) pt103.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3019259043/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (61255287/100000000) := sin_encl2 _ (5095/2048) (iadd (3019259043/5000000000) (61255287/100000000) (imul_nn (6081977813/10000000000) (6082068973/10000000000) pt103.2 hd10.1 (by norm_num)) (imul_nx (-43459727/10000000000) (43459727/10000000000) pt103.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1215801441/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2368260001/10000000000) := imul_px (-1215801441/5000000000) (-2368260001/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1809225351/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (373722103/2000000000) := imul_nn (1809225351/10000000000) (373722103/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (6546740687/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (10955549/15625000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16188246071/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8226106537/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1355373/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1355373/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2653/1024) (2963/524288) (by norm_num) hx11
  have hc11 : (-8550782487/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8491492933/10000000000) := cos_encl2 _ (2653/1024) (isub (-8550782487/10000000000) (-8491492933/10000000000) (imul_py (-8521205751/10000000000) (-8521069669/10000000000) pt104.1 hd11.1 (by norm_num)) (imul_px (-924273/312500000) (924273/312500000) pt104.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (162037943/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (422529/800000) := sin_encl2 _ (2653/1024) (iadd (162037943/312500000) (422529/800000) (imul_nn (5233371549/10000000000) (5233455127/10000000000) pt104.2 hd11.1 (by norm_num)) (imul_nx (-48157373/10000000000) (48157373/10000000000) pt104.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2483350323/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1210179571/5000000000) := imul_px (-2483350323/10000000000) (-1210179571/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1477959251/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1533905713/10000000000) := imul_nn (1477959251/10000000000) (1533905713/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1015847591/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2295596109/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33854451393/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34438331861/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2809177/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2821799/1048576) := imul_nn (2809177/1048576) (2821799/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5499/2048) (6311/1048576) (by norm_num) hx12
  have hc12 : (-4501195327/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4474581487/5000000000) := cos_encl2 _ (5499/2048) (isub (-4501195327/5000000000) (-4474581487/5000000000) (imul_py (-89758581/100000000) (-1121961941/1250000000) pt105.1 hd12.1 (by norm_num)) (imul_px (-13266277/5000000000) (13266277/5000000000) pt105.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4354295531/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4462420271/10000000000) := sin_encl2 _ (5499/2048) (iadd (4354295531/10000000000) (4462420271/10000000000) (imul_nn (2204158989/5000000000) (4305076/9765625) pt105.2 hd12.1 (by norm_num)) (imul_nx (-54022447/10000000000) (54022447/10000000000) pt105.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2499799753/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1218619789/5000000000) := imul_px (-2499799753/10000000000) (-1218619789/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (592930391/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1239132751/10000000000) := imul_nn (592930391/5000000000) (1239132751/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1563590611/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3365551/15625000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1401612487/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8919366153/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp45 rp46 h1 h2
  have hx13 : (181229/65536) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (182035/65536) := imul_nn (181229/65536) (182035/65536) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1419/512) (403/65536) (by norm_num) hx13
  have hc13 : (-9345124847/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1860092517/2000000000) := cos_encl2 _ (1419/512) (isub (-9345124847/10000000000) (-1860092517/2000000000) (imul_py (-186457637/200000000) (-4661352791/5000000000) pt106.1 hd13.1 (by norm_num)) (imul_px (-22242997/10000000000) (22242997/10000000000) pt106.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (444970787/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3674492933/10000000000) := sin_encl2 _ (1419/512) (iadd (444970787/1250000000) (3674492933/10000000000) (imul_nn (3617095419/10000000000) (361716381/1000000000) pt106.2 hd13.1 (by norm_num)) (imul_nx (-57329123/10000000000) (57329123/10000000000) pt106.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2490051293/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-485796759/2000000000) := imul_px (-2490051293/10000000000) (-485796759/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (929697267/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (489542731/5000000000) := imul_nn (929697267/10000000000) (489542731/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-463230341/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-55006231/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17985004721/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18328275037/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (65534767/5000000000) (448754393/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (38780166429/10000000000) (9923042657/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-32370666809/10000000000) (-6315357867/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3270284577/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4282067843/5000000000) := iadd (3270284577/5000000000) (4282067843/5000000000) (iadd (38911235963/10000000000) (40140925021/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-125397901/1250000000) (-296517963/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-17755516443/10000000000) (-2142744703/1250000000) hM hI13 (by norm_num)
  have f3 := icmul (12086064471/10000000000) (6364055503/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (341066341/1000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5372934009/10000000000) := isub (341066341/1000000000) (5372934009/10000000000) (isub (1008673401/625000000) (218237481/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3270284577/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (341066341/1000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (33/64) (67/128) (693/640) (2235183/8388608) (3270284577/5000000000) (341066341/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (693/640) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (786545/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (786545/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1935/1048576) (by norm_num) hx2
  have hc2 : (1822736003/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7316166521/10000000000) := cos_encl2 _ (385/512) (isub (1822736003/2500000000) (7316166521/10000000000) (imul_nn (912943631/1250000000) (1460712297/2000000000) pt107.1 hd2.1 (by norm_num)) (imul_px (-3151259/2500000000) (3151259/2500000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3408588029/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (427758943/625000000) := sin_encl2 _ (385/512) (iadd (3408588029/5000000000) (427758943/625000000) (imul_nn (6830653757/10000000000) (6830665389/10000000000) pt107.2 hd2.1 (by norm_num)) (imul_px (-13477699/10000000000) (13477699/10000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2536198729/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5117585399/10000000000) := imul_nn (2536198729/5000000000) (5117585399/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4742791393/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4787409723/10000000000) := imul_nn (4742791393/10000000000) (4787409723/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7536198729/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15117585399/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4742791393/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4787409723/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78327/65536) := imul_nn (77961/65536) (78327/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1221/1024) (183/65536) (by norm_num) hx3
  have hc3 : (3668504451/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1860207473/5000000000) := cos_encl2 _ (1221/1024) (isub (3668504451/10000000000) (1860207473/5000000000) (imul_nn (230903281/625000000) (3694466901/10000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-5189609/2000000000) (5189609/2000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9282166761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9302835543/10000000000) := sin_encl2 _ (1221/1024) (iadd (9282166761/10000000000) (9302835543/10000000000) (imul_nn (9292483037/10000000000) (9292519267/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_px (-2579069/2500000000) (2579069/2500000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (32252681/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (105571297/500000000) := imul_nn (32252681/156250000) (105571297/500000000) hp3 hc3 (by norm_num)
  have hi3 : (5222832663/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (65994817/125000000) := imul_nn (5222832663/10000000000) (65994817/125000000) hp3 hs3 (by norm_num)
  have hS3 : (8568284521/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17229011339/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1245703007/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10066995083/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (787007/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (790465/524288) := imul_nn (787007/524288) (790465/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3081/2048) (1729/524288) (by norm_num) hx4
  have hc4 : (630621107/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (696435481/10000000000) := cos_encl2 _ (3081/2048) (isub (630621107/10000000000) (696435481/10000000000) (imul_nn (663526489/10000000000) (663530099/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_px (-16452691/5000000000) (16452691/5000000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4987859827/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9980150301/10000000000) := sin_encl2 _ (3081/2048) (iadd (4987859827/5000000000) (9980150301/10000000000) (imul_nn (1247238481/1250000000) (9977962107/10000000000) pt109.2 hd4.1 (by norm_num)) (imul_px (-1094097/5000000000) (1094097/5000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (61046051/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (17037813/500000000) := imul_nn (61046051/2000000000) (17037813/500000000) hp4 hc4 (by norm_num)
  have hi4 : (4828400801/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (244157483/500000000) := imul_nn (4828400801/10000000000) (244157483/500000000) hp4 hs4 (by norm_num)
  have hS4 : (17441799297/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17569767599/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14794024857/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14950144743/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1827373/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835475/1048576) := imul_nn (1827373/1048576) (1835475/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3577/2048) (4051/1048576) (by norm_num) hx5
  have hc5 : (-223356983/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-855383421/5000000000) := cos_encl2 _ (3577/2048) (isub (-223356983/1250000000) (-855383421/5000000000) (imul_py (-1748817879/10000000000) (-1748804827/10000000000) pt110.1 hd5.1 (by norm_num)) (imul_px (-7607597/2000000000) (7607597/2000000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2459766157/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2463162661/2500000000) := sin_encl2 _ (3577/2048) (iadd (2459766157/2500000000) (2463162661/2500000000) (imul_nn (9845820897/10000000000) (15753431/16000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-6756269/10000000000) (6756269/10000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-779261593/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-147351161/2000000000) := imul_px (-779261593/10000000000) (-147351161/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4237274071/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1074204191/2500000000) := imul_nn (4237274071/10000000000) (1074204191/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2082817213/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8416505897/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1189456183/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19246961507/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2034377/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2034377/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1991/1024) (4407/1048576) (by norm_num) hx6
  have hc6 : (-3688262569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721993983/2000000000) := cos_encl2 _ (1991/1024) (isub (-3688262569/10000000000) (-721993983/2000000000) (imul_py (-3649132357/10000000000) (-3649100127/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_px (-9782553/2500000000) (9782553/2500000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996339/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (932575203/1000000000) := sin_encl2 _ (1991/1024) (iadd (9294996339/10000000000) (932575203/1000000000) (imul_nn (9310333069/10000000000) (93104153/100000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-1533673/1000000000) (1533673/1000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-183019677/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-141315517/1000000000) := imul_px (-183019677/1250000000) (-141315517/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1819304931/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (462764267/1250000000) := imul_nn (1819304931/5000000000) (462764267/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (59368673/39062500) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (963741039/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2266990879/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22949075643/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17339/8192) := imul_nn (17261/8192) (17339/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4325/2048) (39/8192) (by norm_num) hx7
  have hc7 : (-5190914861/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239877/10000000000) := cos_encl2 _ (4325/2048) (isub (-5190914861/10000000000) (-5109239877/10000000000) (imul_py (-5150106551/10000000000) (-5150048187/10000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-4080831/1000000000) (4080831/1000000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8547222287/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8596356087/10000000000) := sin_encl2 _ (4325/2048) (iadd (8547222287/10000000000) (8596356087/10000000000) (imul_nn (8571740617/10000000000) (8571837757/10000000000) pt112.2 hd7.1 (by norm_num)) (imul_nx (-2451833/1000000000) (2451833/1000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-59475821/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-92250787/500000000) := imul_px (-59475821/312500000) (-92250787/500000000) hp7 hc7 (by norm_num)
  have hi7 : (3086517767/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (315181643/1000000000) := imul_nn (3086517767/10000000000) (315181643/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (415473563/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3393710221/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25756426557/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26100892073/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2360661/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2371243/1048576) := imul_nn (2360661/1048576) (2371243/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (5291/1048576) (by norm_num) hx8
  have hc8 : (-6370057487/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6291859423/10000000000) := cos_encl2 _ (4621/2048) (isub (-6370057487/10000000000) (-6291859423/10000000000) (imul_py (-3165499377/5000000000) (-1582729539/2500000000) pt113.1 hd8.1 (by norm_num)) (imul_px (-39058733/10000000000) (39058733/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1927164277/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7772646711/10000000000) := sin_encl2 _ (4621/2048) (iadd (1927164277/2500000000) (7772646711/10000000000) (imul_nn (7740602637/10000000000) (3870350591/5000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-31945529/10000000000) (31945529/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-436031409/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2118691221/10000000000) := imul_px (-436031409/2000000000) (-2118691221/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1297888513/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2660194279/10000000000) := imul_nn (1297888513/5000000000) (2660194279/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11114996971/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11456149663/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28352203583/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1797567897/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1247319/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252777/524288) := imul_nn (1247319/524288) (1252777/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4883/2048) (2729/524288) (by norm_num) hx9
  have hc9 : (-456411711/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-180774323/250000000) := cos_encl2 _ (4883/2048) (isub (-456411711/625000000) (-180774323/250000000) (imul_py (-726682937/1000000000) (-3633365463/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_px (-17879003/5000000000) (17879003/5000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6831812013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6907555017/10000000000) := sin_encl2 _ (4883/2048) (iadd (6831812013/10000000000) (6907555017/10000000000) (imul_nn (6869636983/10000000000) (6869730047/10000000000) pt114.2 hd9.1 (by norm_num)) (imul_nx (-3782497/1000000000) (3782497/1000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1176022659/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1144669783/5000000000) := imul_px (-1176022659/5000000000) (-1144669783/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (86518579/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1112405891/5000000000) := imul_nn (86518579/400000000) (1112405891/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8762951653/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9166810097/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15257584029/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15492949067/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2614109/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2625699/1048576) := imul_nn (2614109/1048576) (2625699/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5117/2048) (5795/1048576) (by norm_num) hx10
  have hc10 : (-4017900261/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7969399029/10000000000) := cos_encl2 _ (5117/2048) (isub (-4017900261/5000000000) (-7969399029/10000000000) (imul_py (-4001330441/5000000000) (-8002538669/10000000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-828491/250000000) (828491/250000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5952131897/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3020338783/5000000000) := sin_encl2 _ (5117/2048) (iadd (5952131897/10000000000) (3020338783/5000000000) (imul_nn (187386217/312500000) (5996450519/10000000000) pt115.2 hd10.1 (by norm_num)) (imul_nx (-44227047/10000000000) (44227047/10000000000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2451344543/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-298468071/1250000000) := imul_px (-2451344543/10000000000) (-298468071/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (445835707/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (460681607/2500000000) := imul_nn (445835707/2500000000) (460681607/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (631160711/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6779065529/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16149255443/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16414312281/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (170157/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (170899/65536) := imul_nn (170157/65536) (170899/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5329/2048) (371/65536) (by norm_num) hx11
  have hc11 : (-215213109/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1068777599/1250000000) := cos_encl2 _ (5329/2048) (isub (-215213109/250000000) (-1068777599/1250000000) (imul_py (-8579441313/10000000000) (-8579303839/10000000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-29083047/10000000000) (29083047/10000000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2544389673/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5185998287/10000000000) := sin_encl2 _ (5329/2048) (iadd (2544389673/5000000000) (5185998287/10000000000) (imul_nn (642168457/1250000000) (5137429977/10000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-4856831/1000000000) (4856831/1000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-500023987/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-152318659/625000000) := imul_px (-500023987/2000000000) (-152318659/625000000) hp11 hc11 (by norm_num)
  have hi11 : (1450472103/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (60245483/400000000) := imul_nn (1450472103/10000000000) (60245483/400000000) hp11 hs11 (by norm_num)
  have hS11 : (152459487/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (868393397/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33748982989/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34334761637/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2820923/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2833605/1048576) := imul_nn (2820923/1048576) (2833605/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2761/1024) (6341/1048576) (by norm_num) hx12
  have hc12 : (-2262711709/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4499293481/5000000000) := cos_encl2 _ (2761/1024) (isub (-2262711709/2500000000) (-4499293481/5000000000) (imul_py (-9024799407/10000000000) (-9024634391/10000000000) pt117.1 hd12.1 (by norm_num)) (imul_px (-26047429/10000000000) (26047429/10000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1063166221/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4361894059/10000000000) := sin_encl2 _ (2761/1024) (iadd (1063166221/2500000000) (4361894059/10000000000) (imul_nn (1076810023/2500000000) (4307318851/10000000000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-6821901/1250000000) (6821901/1250000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2513255151/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1225349921/5000000000) := imul_px (-2513255151/10000000000) (-1225349921/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1158182413/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (605609227/5000000000) := imul_nn (1158182413/10000000000) (605609227/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (162279003/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1891267143/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17453582701/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35545980091/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp45 rp46 h1 h2
  have hx13 : (181995/65536) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (182805/65536) := imul_nn (181995/65536) (182805/65536) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1425/512) (405/65536) (by norm_num) hx13
  have hc13 : (-9386306079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-186855477/200000000) := cos_encl2 _ (1425/512) (isub (-9386306079/10000000000) (-186855477/200000000) (imul_py (-4682314687/5000000000) (-1872890111/2000000000) pt118.1 hd13.1 (by norm_num)) (imul_px (-4335341/2000000000) (4335341/2000000000) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1724863407/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (445692131/1250000000) := sin_encl2 _ (1425/512) (iadd (1724863407/5000000000) (445692131/1250000000) (imul_nn (3507598441/10000000000) (3507665421/10000000000) pt118.2 hd13.1 (by norm_num)) (imul_nx (-57871627/10000000000) (57871627/10000000000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2501024221/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1220017073/5000000000) := imul_px (-2501024221/10000000000) (-1220017073/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (225239617/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (237513417/2500000000) := imul_nn (225239617/2500000000) (237513417/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1202792197/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-548767003/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3580812387/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36496033759/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp120 rp121 h1 h2
  have hx14 : (2996373/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3009387/1048576) := imul_nn (2996373/1048576) (3009387/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5865/2048) (6507/1048576) (by norm_num) hx14
  have hc14 : (-4816783539/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9599342823/10000000000) := cos_encl2 _ (5865/2048) (isub (-4816783539/5000000000) (-9599342823/10000000000) (imul_py (-2404136883/2500000000) (-9616362369/10000000000) pt119.1 hd14.1 (by norm_num)) (imul_px (-8509773/5000000000) (8509773/5000000000) pt119.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1341450047/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (560461001/2000000000) := sin_encl2 _ (5865/2048) (iadd (1341450047/5000000000) (560461001/2000000000) (imul_nn (548515229/2000000000) (1371314477/5000000000) pt119.2 hd14.1 (by norm_num)) (imul_nx (-59676051/10000000000) (59676051/10000000000) pt119.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1235336189/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-241165321/1000000000) := imul_px (-1235336189/5000000000) (-241165321/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (21063371/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (179673259/2500000000) := imul_nn (21063371/312500000) (179673259/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-146938583/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2960420213/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18241075871/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7442945359/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (1410825257/10000000000) (444833601/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (39503329933/10000000000) (4047101539/1000000000) hT hI14 (by norm_num)
  have e3 := icmul (-8647353323/2500000000) (-1688157247/500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (3162370949/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (4243602427/5000000000) := iadd (3162370949/5000000000) (4243602427/5000000000) (iadd (4091415519/1000000000) (21125174897/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1997446363/5000000000) (-3205580011/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-4506470823/2500000000) (-17386025439/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (147443597/156250000) (1257712813/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3329430209/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5383913073/10000000000) := isub (3329430209/10000000000) (5383913073/10000000000) (isub (13391132713/10000000000) (14820303281/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3162370949/5000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3329430209/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (33/64) (67/128) (87/80) (268923/1048576) (3162370949/5000000000) (3329430209/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (69/64) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (48975/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (49201/65536) := imul_nn (48975/65536) (49201/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (113/65536) (by norm_num) hx2
  have hc2 : (1827947539/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1833820653/2500000000) := cos_encl2 _ (767/1024) (isub (1827947539/2500000000) (1833820653/2500000000) (imul_nn (366176547/500000000) (1830885457/2500000000) pt95.1 hd2.1 (by norm_num)) (imul_px (-733799/625000000) (733799/625000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3398300631/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6821866519/10000000000) := sin_encl2 _ (767/1024) (iadd (3398300631/5000000000) (6821866519/10000000000) (imul_nn (6809228829/10000000000) (851154869/1250000000) pt95.2 hd2.1 (by norm_num)) (imul_px (-12627567/10000000000) (12627567/10000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5059428233/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5103246543/10000000000) := imul_nn (5059428233/10000000000) (5103246543/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4702940809/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4746056637/10000000000) := imul_nn (4702940809/10000000000) (4746056637/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15059428233/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15103246543/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4702940809/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4746056637/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt96.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1037738403/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (424058781/2000000000) := imul_nn (1037738403/5000000000) (424058781/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (322963889/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2611427401/5000000000) := imul_nn (322963889/625000000) (2611427401/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17134905039/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (538235639/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9870363033/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9968911439/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4 : (48975/32768) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (49201/32768) := imul_nn (48975/32768) (49201/32768) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (113/32768) (by norm_num) hx4
  have hc4 : (21639219/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (761246629/10000000000) := cos_encl2 _ (767/512) (isub (21639219/312500000) (761246629/10000000000) (imul_nn (726848657/10000000000) (36342649/500000000) pt97.1 hd4.1 (by norm_num)) (imul_px (-34393649/10000000000) (34393649/10000000000) pt97.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (623186463/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9976055799/10000000000) := sin_encl2 _ (767/512) (iadd (623186463/625000000) (9976055799/10000000000) (imul_nn (9973489951/10000000000) (1246693657/1250000000) pt97.2 hd4.1 (by norm_num)) (imul_px (-2506543/10000000000) (2506543/10000000000) pt97.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (41443561/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (5757113/156250000) := imul_nn (41443561/1250000000) (5757113/156250000) hp4 hc4 (by norm_num)
  have hi4 : (4774121701/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2414283237/5000000000) := imul_nn (4774121701/10000000000) (2414283237/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17466453527/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (109949973/62500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7322242367/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14797477913/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (909545/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (909545/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3561/2048) (2071/524288) (by norm_num) hx5
  have hc5 : (-1710789479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-40822149/250000000) := cos_encl2 _ (3561/2048) (isub (-1710789479/10000000000) (-40822149/250000000) (imul_py (-835922121/5000000000) (-1671831197/10000000000) pt98.1 hd5.1 (by norm_num)) (imul_px (-38945237/10000000000) (38945237/10000000000) pt98.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9852575499/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2466465097/2500000000) := sin_encl2 _ (3561/2048) (iadd (9852575499/10000000000) (2466465097/2500000000) (imul_nn (9859179483/10000000000) (2464814101/2500000000) pt98.2 hd5.1 (by norm_num)) (imul_nx (-412749/625000000) (412749/625000000) pt98.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-46047879/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-173607257/2500000000) := imul_px (-46047879/625000000) (-173607257/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (523759359/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4248816827/10000000000) := imul_nn (523759359/1250000000) (4248816827/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16729687463/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4224391663/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9417279803/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (952314737/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6 : (253197/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (254323/131072) := imul_nn (253197/131072) (254323/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3965/2048) (563/131072) (by norm_num) hx6
  have hc6 : (-180592201/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3531570641/10000000000) := cos_encl2 _ (3965/2048) (isub (-180592201/500000000) (-3531570641/10000000000) (imul_py (-1785861903/5000000000) (-714338171/2000000000) pt99.1 hd6.1 (by norm_num)) (imul_px (-20060107/5000000000) (20060107/5000000000) pt99.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4662478439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9355726647/10000000000) := sin_encl2 _ (3965/2048) (iadd (4662478439/5000000000) (9355726647/10000000000) (imul_nn (9340298679/10000000000) (4670192423/5000000000) pt99.2 hd6.1 (by norm_num)) (imul_nx (-15341801/10000000000) (15341801/10000000000) pt99.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-706944941/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-681624037/5000000000) := imul_px (-706944941/5000000000) (-681624037/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1799798277/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (915596519/2500000000) := imul_nn (1799798277/5000000000) (915596519/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (15315797581/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7767159289/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (35053369/15625000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1419292551/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7 : (2199843/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209501/1048576) := imul_nn (2199843/1048576) (2209501/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2153/1024) (4829/1048576) (by norm_num) hx7
  have hc7 : (-2555028169/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5030614243/10000000000) := cos_encl2 _ (2153/1024) (isub (-2555028169/5000000000) (-5030614243/10000000000) (imul_py (-202814487/400000000) (-2535154203/5000000000) pt100.1 hd7.1 (by norm_num)) (imul_px (-39694163/10000000000) (39694163/10000000000) pt100.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (859580559/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8642598003/10000000000) := sin_encl2 _ (2153/1024) (iadd (859580559/1000000000) (8642598003/10000000000) (imul_nn (1723831219/2000000000) (4309623749/5000000000) pt100.2 hd7.1 (by norm_num)) (imul_nx (-4670101/2000000000) (4670101/2000000000) pt100.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-18453121/100000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-357842951/2000000000) := imul_px (-18453121/100000000) (-357842951/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1528614743/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3120961807/10000000000) := imul_nn (1528614743/5000000000) (3120961807/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13470485481/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13745103823/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12745692823/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25829642623/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8 : (1175201/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175201/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4601/2048) (2655/524288) (by norm_num) hx8
  have hc8 : (-786826937/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-49724119/80000000) := cos_encl2 _ (4601/2048) (isub (-786826937/1250000000) (-49724119/80000000) (imul_py (-781888161/1250000000) (-6255025083/10000000000) pt101.1 hd8.1 (by norm_num)) (imul_px (-617347/156250000) (617347/156250000) pt101.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3885190647/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (979229147/1250000000) := sin_encl2 _ (4601/2048) (iadd (3885190647/5000000000) (979229147/1250000000) (imul_nn (3901028607/5000000000) (975269657/1250000000) pt101.2 hd8.1 (by norm_num)) (imul_nx (-395949/125000000) (395949/125000000) pt101.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-423924233/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-411851229/2000000000) := imul_px (-423924233/2000000000) (-411851229/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (514879483/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (659482641/2500000000) := imul_nn (514879483/2000000000) (659482641/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (2837716079/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5842923839/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28065783061/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28467573187/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (1241967/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1241967/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2431/1024) (2705/524288) (by norm_num) hx9
  have hc9 : (-3615916561/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7160085129/10000000000) := cos_encl2 _ (2431/1024) (isub (-3615916561/5000000000) (-7160085129/10000000000) (imul_py (-3598003507/5000000000) (-7195911237/10000000000) pt102.1 hd9.1 (by norm_num)) (imul_px (-8956527/2500000000) (8956527/2500000000) pt102.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3453330819/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3490503951/5000000000) := sin_encl2 _ (2431/1024) (iadd (3453330819/5000000000) (3490503951/5000000000) (imul_nn (6943788559/10000000000) (6943880981/10000000000) pt102.2 hd9.1 (by norm_num)) (imul_nx (-37126921/10000000000) (37126921/10000000000) pt102.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2289614063/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-445663021/2000000000) := imul_px (-2289614063/10000000000) (-445663021/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (429889259/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1105101127/5000000000) := imul_nn (429889259/2000000000) (1105101127/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (9061250253/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9457532573/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7553807339/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30677775441/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp72 rp73 h1 h2
  have hx10 : (2602899/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2602899/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5095/2048) (5741/1048576) (by norm_num) hx10
  have hc10 : (-1594216999/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1976091707/2500000000) := cos_encl2 _ (5095/2048) (isub (-1594216999/2000000000) (-1976091707/2500000000) (imul_py (-3968892699/5000000000) (-317506657/400000000) pt103.1 hd10.1 (by norm_num)) (imul_px (-33299597/10000000000) (33299597/10000000000) pt103.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3019259043/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (61255287/100000000) := sin_encl2 _ (5095/2048) (iadd (3019259043/5000000000) (61255287/100000000) (imul_nn (6081977813/10000000000) (6082068973/10000000000) pt103.2 hd10.1 (by norm_num)) (imul_nx (-43459727/10000000000) (43459727/10000000000) pt103.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-597063021/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2326038119/10000000000) := imul_px (-597063021/2500000000) (-2326038119/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1776970067/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1835296787/10000000000) := imul_nn (1776970067/10000000000) (1835296787/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6672998169/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3565747227/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31992199423/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8128268057/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1699301413/5000000000) (-3127967891/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (17245795001/5000000000) (17602780511/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-597063021/250000000) (-2326038119/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (225327073/312500000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (8817211941/10000000000) := iadd (225327073/312500000) (8817211941/10000000000) (iadd (3886623397/1250000000) (32077593131/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (143886523/200000000) (7722071339/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1936813873/1250000000) (-14996343479/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (1776970067/1000000000) (1835296787/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3837701759/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (5446881653/10000000000) := isub (3837701759/10000000000) (5446881653/10000000000) (isub (22190669629/10000000000) (23216582323/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (225327073/312500000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3837701759/10000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (67/128) (17/32) (693/640) (628337/2097152) (225327073/312500000) (3837701759/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (693/640) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (786545/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (786545/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1935/1048576) (by norm_num) hx2
  have hc2 : (1822736003/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7316166521/10000000000) := cos_encl2 _ (385/512) (isub (1822736003/2500000000) (7316166521/10000000000) (imul_nn (912943631/1250000000) (1460712297/2000000000) pt107.1 hd2.1 (by norm_num)) (imul_px (-3151259/2500000000) (3151259/2500000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3408588029/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (427758943/625000000) := sin_encl2 _ (385/512) (iadd (3408588029/5000000000) (427758943/625000000) (imul_nn (6830653757/10000000000) (6830665389/10000000000) pt107.2 hd2.1 (by norm_num)) (imul_px (-13477699/10000000000) (13477699/10000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5045003643/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5089947243/10000000000) := imul_nn (5045003643/10000000000) (5089947243/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2358588819/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4761554721/10000000000) := imul_nn (2358588819/5000000000) (4761554721/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15045003643/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15089947243/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2358588819/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4761554721/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78327/65536) := imul_nn (77961/65536) (78327/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1221/1024) (183/65536) (by norm_num) hx3
  have hc3 : (3668504451/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1860207473/5000000000) := cos_encl2 _ (1221/1024) (isub (3668504451/10000000000) (1860207473/5000000000) (imul_nn (230903281/625000000) (3694466901/10000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-5189609/2000000000) (5189609/2000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9282166761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9302835543/10000000000) := sin_encl2 _ (1221/1024) (iadd (9282166761/10000000000) (9302835543/10000000000) (imul_nn (9292483037/10000000000) (9292519267/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_px (-2579069/2500000000) (2579069/2500000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2046530759/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2093381373/10000000000) := imul_nn (2046530759/10000000000) (2093381373/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1035639457/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (261723261/500000000) := imul_nn (1035639457/2000000000) (261723261/500000000) hp3 hs3 (by norm_num)
  have hS3 : (8545767201/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2147916077/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9895374923/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9996019941/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4 : (787007/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (790465/524288) := imul_nn (787007/524288) (790465/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3081/2048) (1729/524288) (by norm_num) hx4
  have hc4 : (630621107/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (696435481/10000000000) := cos_encl2 _ (3081/2048) (isub (630621107/10000000000) (696435481/10000000000) (imul_nn (663526489/10000000000) (663530099/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_px (-16452691/5000000000) (16452691/5000000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4987859827/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9980150301/10000000000) := sin_encl2 _ (3081/2048) (iadd (4987859827/5000000000) (9980150301/10000000000) (imul_nn (1247238481/1250000000) (9977962107/10000000000) pt109.2 hd4.1 (by norm_num)) (imul_px (-1094097/5000000000) (1094097/5000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (75485581/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (337085627/10000000000) := imul_nn (75485581/2500000000) (337085627/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2388194711/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4830548277/10000000000) := imul_nn (2388194711/5000000000) (4830548277/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8696738363/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17520414243/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2934352869/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7413284109/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (1827373/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835475/1048576) := imul_nn (1827373/1048576) (1835475/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3577/2048) (4051/1048576) (by norm_num) hx5
  have hc5 : (-223356983/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-855383421/5000000000) := cos_encl2 _ (3577/2048) (isub (-223356983/1250000000) (-855383421/5000000000) (imul_py (-1748817879/10000000000) (-1748804827/10000000000) pt110.1 hd5.1 (by norm_num)) (imul_px (-7607597/2000000000) (7607597/2000000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2459766157/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2463162661/2500000000) := sin_encl2 _ (3577/2048) (iadd (2459766157/2500000000) (2463162661/2500000000) (imul_nn (9845820897/10000000000) (15753431/16000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-6756269/10000000000) (6756269/10000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-769524701/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-145509997/2000000000) := imul_px (-769524701/10000000000) (-145509997/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (261520563/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2121563969/5000000000) := imul_nn (261520563/625000000) (2121563969/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (664958081/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8396432129/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18856093353/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4767424039/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6 : (2034377/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2034377/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1991/1024) (4407/1048576) (by norm_num) hx6
  have hc6 : (-3688262569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721993983/2000000000) := cos_encl2 _ (1991/1024) (isub (-3688262569/10000000000) (-721993983/2000000000) (imul_py (-3649132357/10000000000) (-3649100127/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_px (-9782553/2500000000) (9782553/2500000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996339/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (932575203/1000000000) := sin_encl2 _ (1991/1024) (iadd (9294996339/10000000000) (932575203/1000000000) (imul_nn (9310333069/10000000000) (93104153/100000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-1533673/1000000000) (1533673/1000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1443804633/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-696755783/5000000000) := imul_px (-1443804633/10000000000) (-696755783/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3588031261/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1825326117/5000000000) := imul_nn (3588031261/10000000000) (1825326117/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (237189803/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3849838173/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11222062307/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2272034839/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17339/8192) := imul_nn (17261/8192) (17339/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4325/2048) (39/8192) (by norm_num) hx7
  have hc7 : (-5190914861/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239877/10000000000) := cos_encl2 _ (4325/2048) (isub (-5190914861/10000000000) (-5109239877/10000000000) (imul_py (-5150106551/10000000000) (-5150048187/10000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-4080831/1000000000) (4080831/1000000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8547222287/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8596356087/10000000000) := sin_encl2 _ (4325/2048) (iadd (8547222287/10000000000) (8596356087/10000000000) (imul_nn (8571740617/10000000000) (8571837757/10000000000) pt112.2 hd7.1 (by norm_num)) (imul_nx (-2451833/1000000000) (2451833/1000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-14644619/78125000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-908589581/5000000000) := imul_px (-14644619/78125000) (-908589581/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (759987523/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3104263211/10000000000) := imul_nn (759987523/2500000000) (3104263211/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (41580113/31250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1358217353/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12742037353/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25824611601/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8 : (2360661/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2371243/1048576) := imul_nn (2360661/1048576) (2371243/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (5291/1048576) (by norm_num) hx8
  have hc8 : (-6370057487/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6291859423/10000000000) := cos_encl2 _ (4621/2048) (isub (-6370057487/10000000000) (-6291859423/10000000000) (imul_py (-3165499377/5000000000) (-1582729539/2500000000) pt113.1 hd8.1 (by norm_num)) (imul_px (-39058733/10000000000) (39058733/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1927164277/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7772646711/10000000000) := sin_encl2 _ (4621/2048) (iadd (1927164277/2500000000) (7772646711/10000000000) (imul_nn (7740602637/10000000000) (3870350591/5000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-31945529/10000000000) (31945529/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-214502517/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1042274891/5000000000) := imul_px (-214502517/1000000000) (-1042274891/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (510789527/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1308663451/5000000000) := imul_nn (510789527/2000000000) (1308663451/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1116061099/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2874405937/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28038022341/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28441938503/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (1247319/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252777/524288) := imul_nn (1247319/524288) (1252777/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4883/2048) (2729/524288) (by norm_num) hx9
  have hc9 : (-456411711/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-180774323/250000000) := cos_encl2 _ (4883/2048) (isub (-456411711/625000000) (-180774323/250000000) (imul_py (-726682937/1000000000) (-3633365463/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_px (-17879003/5000000000) (17879003/5000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6831812013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6907555017/10000000000) := sin_encl2 _ (4883/2048) (iadd (6831812013/10000000000) (6907555017/10000000000) (imul_nn (6869636983/10000000000) (6869730047/10000000000) pt114.2 hd9.1 (by norm_num)) (imul_nx (-3782497/1000000000) (3782497/1000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1156007507/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1125188171/5000000000) := imul_px (-1156007507/5000000000) (-1125188171/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1063076041/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (68342091/312500000) := imul_nn (1063076041/5000000000) (68342091/312500000) hp9 hs9 (by norm_num)
  have hS9 : (1106074497/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4623623703/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30164174423/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6125777083/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp72 rp73 h1 h2
  have hx10 : (2614109/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2625699/1048576) := imul_nn (2614109/1048576) (2625699/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5117/2048) (5795/1048576) (by norm_num) hx10
  have hc10 : (-4017900261/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7969399029/10000000000) := cos_encl2 _ (5117/2048) (isub (-4017900261/5000000000) (-7969399029/10000000000) (imul_py (-4001330441/5000000000) (-8002538669/10000000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-828491/250000000) (828491/250000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5952131897/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3020338783/5000000000) := sin_encl2 _ (5117/2048) (iadd (5952131897/10000000000) (3020338783/5000000000) (imul_nn (187386217/312500000) (5996450519/10000000000) pt115.2 hd10.1 (by norm_num)) (imul_nx (-44227047/10000000000) (44227047/10000000000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2407641789/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-234517531/1000000000) := imul_px (-2407641789/10000000000) (-234517531/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1751548983/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1809874163/10000000000) := imul_nn (1751548983/10000000000) (1809874163/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6440954187/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (215689753/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15957861703/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16219379789/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11 : (170157/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (170899/65536) := imul_nn (170157/65536) (170899/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5329/2048) (371/65536) (by norm_num) hx11
  have hc11 : (-215213109/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1068777599/1250000000) := cos_encl2 _ (5329/2048) (isub (-215213109/250000000) (-1068777599/1250000000) (imul_py (-8579441313/10000000000) (-8579303839/10000000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-29083047/10000000000) (29083047/10000000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2544389673/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5185998287/10000000000) := sin_encl2 _ (5329/2048) (iadd (2544389673/5000000000) (5185998287/10000000000) (imul_nn (642168457/1250000000) (5137429977/10000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-4856831/1000000000) (4856831/1000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-98148783/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2391868117/10000000000) := imul_px (-98148783/400000000) (-2391868117/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (355888151/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (295636859/2000000000) := imul_nn (355888151/2500000000) (295636859/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (996808653/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4510203979/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3333927601/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33916943873/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-537348521/2500000000) (-58406757/312500000) hM hS11 (by norm_num)
  have e2 := imul_nn (9025046201/2500000000) (18442338231/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-1079636613/400000000) (-26310549287/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (1391975079/2000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (8705110951/10000000000) := iadd (1391975079/2000000000) (8705110951/10000000000) (iadd (106096221/31250000) (17507830119/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2158713739/5000000000) (1226211707/2500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-3232708713/2000000000) (-15627785629/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (3914769661/2500000000) (3252005449/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1842592931/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5409311749/10000000000) := isub (1842592931/5000000000) (5409311749/10000000000) (isub (19945213107/10000000000) (21068390393/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1391975079/2000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1842592931/5000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (67/128) (17/32) (87/80) (597759/2097152) (1391975079/2000000000) (1842592931/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (171/160) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  rcases le_total t (69/64) with g1 | g1
  · 
    rcases le_total σ (67/128) with g2 | g2
    · 
      rcases le_total t (687/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (67/128) with g4 | g4
    · 
      rcases le_total t (693/640) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      rcases le_total t (693/640) with g6 | g6
      · 
        exact bx5 σ t g4 h2 g1 g6
      · 
        exact bx6 σ t g4 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (171/160) ≤ |s.im| → |s.im| ≤ (87/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c43
end EM

#print axioms EM.RB_T120_c43.zeta_ne_zero_rect
