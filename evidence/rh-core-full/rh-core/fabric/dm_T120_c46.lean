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

namespace RB_T120_c46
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

theorem pt0 : ((7280171867/10000000000) ≤ Real.cos (1547/2048) ∧ Real.cos (1547/2048) ≤ (1820042967/2500000000)) ∧ ((428474299/625000000) ≤ Real.sin (1547/2048) ∧ Real.sin (1547/2048) ≤ (1371117757/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((364904941/1000000000) ≤ Real.cos (613/512) ∧ Real.cos (613/512) ≤ (3649049411/10000000000)) ∧ ((145475747/156250000) ≤ Real.sin (613/512) ∧ Real.sin (613/512) ≤ (9310447809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((300090241/5000000000) ≤ Real.cos (1547/1024) ∧ Real.cos (1547/1024) ≤ (600180483/10000000000)) ∧ ((249549323/250000000) ≤ Real.sin (1547/1024) ∧ Real.sin (1547/1024) ≤ (9981972921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1820883811/10000000000) ≤ Real.cos (449/256) ∧ Real.cos (449/256) ≤ (-182088381/1000000000)) ∧ ((9832821677/10000000000) ≤ Real.sin (449/256) ∧ Real.sin (449/256) ≤ (4916410839/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-3726289473/10000000000) ≤ Real.cos (3999/2048) ∧ Real.cos (3999/2048) ≤ (-58223273/156250000)) ∧ ((4639902121/5000000000) ≤ Real.sin (3999/2048) ∧ Real.sin (3999/2048) ≤ (9279804243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5225245083/10000000000) ≤ Real.cos (4343/2048) ∧ Real.cos (4343/2048) ≤ (-2612622541/5000000000)) ∧ ((1705248531/2000000000) ≤ Real.sin (4343/2048) ∧ Real.sin (4343/2048) ≤ (266445083/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1281257691/2000000000) ≤ Real.cos (4641/2048) ∧ Real.cos (4641/2048) ≤ (-3203144227/5000000000)) ∧ ((7678506901/10000000000) ≤ Real.sin (4641/2048) ∧ Real.sin (4641/2048) ≤ (3839253451/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7336887681/10000000000) ≤ Real.cos (613/256) ∧ Real.cos (613/256) ≤ (-11463887/15625000)) ∧ ((6794856817/10000000000) ≤ Real.sin (613/256) ∧ Real.sin (613/256) ≤ (3397428409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8066612911/10000000000) ≤ Real.cos (5139/2048) ∧ Real.cos (5139/2048) ≤ (-806661291/1000000000)) ∧ ((369383757/625000000) ≤ Real.sin (5139/2048) ∧ Real.sin (5139/2048) ≤ (5910140113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8636594819/10000000000) ≤ Real.cos (669/256) ∧ Real.cos (669/256) ≤ (-4318297409/5000000000)) ∧ ((2520378441/5000000000) ≤ Real.sin (669/256) ∧ Real.sin (669/256) ≤ (5040756883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1134331871/1250000000) ≤ Real.cos (2773/1024) ∧ Real.cos (2773/1024) ≤ (-9074654967/10000000000)) ∧ ((2100633073/5000000000) ≤ Real.sin (2773/1024) ∧ Real.sin (2773/1024) ≤ (4201266147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9406748781/10000000000) ≤ Real.cos (5725/2048) ∧ Real.cos (5725/2048) ≤ (-470337439/500000000)) ∧ ((3393092597/10000000000) ≤ Real.sin (5725/2048) ∧ Real.sin (5725/2048) ≤ (1696546299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4824654789/5000000000) ≤ Real.cos (2945/1024) ∧ Real.cos (2945/1024) ≤ (-9649309577/10000000000)) ∧ ((164064877/625000000) ≤ Real.sin (2945/1024) ∧ Real.sin (2945/1024) ≤ (2625038033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1963849361/2000000000) ≤ Real.cos (1511/512) ∧ Real.cos (1511/512) ≤ (-2454811701/2500000000)) ∧ ((946360423/5000000000) ≤ Real.sin (1511/512) ∧ Real.sin (1511/512) ≤ (1892720847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4963978339/5000000000) ≤ Real.cos (1547/512) ∧ Real.cos (1547/512) ≤ (-9927956677/10000000000)) ∧ ((239639413/2000000000) ≤ Real.sin (1547/512) ∧ Real.sin (1547/512) ≤ (599098533/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-4992791963/5000000000) ≤ Real.cos (1581/512) ∧ Real.cos (1581/512) ≤ (-399423357/400000000)) ∧ ((536762203/10000000000) ≤ Real.sin (1581/512) ∧ Real.sin (1581/512) ≤ (134190551/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((7256697199/10000000000) ≤ Real.cos (777/1024) ∧ Real.cos (777/1024) ≤ (18141743/25000000)) ∧ ((6880432091/10000000000) ≤ Real.sin (777/1024) ∧ Real.sin (777/1024) ≤ (1720108023/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((3598989727/10000000000) ≤ Real.cos (2463/2048) ∧ Real.cos (2463/2048) ≤ (112468429/312500000)) ∧ ((2332478201/2500000000) ≤ Real.sin (2463/2048) ∧ Real.sin (2463/2048) ≤ (1865982561/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((531930847/10000000000) ≤ Real.cos (777/512) ∧ Real.cos (777/512) ≤ (16622839/312500000)) ∧ ((1248230307/1250000000) ≤ Real.sin (777/512) ∧ Real.sin (777/512) ≤ (9985842457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-94882319/500000000) ≤ Real.cos (451/256) ∧ Real.cos (451/256) ≤ (-1897646379/10000000000)) ∧ ((1963659219/2000000000) ≤ Real.sin (451/256) ∧ Real.sin (451/256) ≤ (306821753/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-1901594919/5000000000) ≤ Real.cos (251/128) ∧ Real.cos (251/128) ≤ (-3803189837/10000000000)) ∧ ((4624276891/5000000000) ≤ Real.sin (251/128) ∧ Real.sin (251/128) ≤ (9248553783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-165753749/312500000) ≤ Real.cos (2181/1024) ∧ Real.cos (2181/1024) ≤ (-5304119967/10000000000)) ∧ ((2119350009/2500000000) ≤ Real.sin (2181/1024) ∧ Real.sin (2181/1024) ≤ (8477400037/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-810120901/1250000000) ≤ Real.cos (4661/2048) ∧ Real.cos (4661/2048) ≤ (-6480967207/10000000000)) ∧ ((1903895087/2500000000) ≤ Real.sin (4661/2048) ∧ Real.sin (4661/2048) ≤ (7615580349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-3703087289/5000000000) ≤ Real.cos (4925/2048) ∧ Real.cos (4925/2048) ≤ (-7406174577/10000000000)) ∧ ((3359634583/5000000000) ≤ Real.sin (4925/2048) ∧ Real.sin (4925/2048) ≤ (6719269167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-4064817053/5000000000) ≤ Real.cos (5161/2048) ∧ Real.cos (5161/2048) ≤ (-1625926821/2000000000)) ∧ ((2911573857/5000000000) ≤ Real.sin (5161/2048) ∧ Real.sin (5161/2048) ≤ (1164629543/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-8692659059/10000000000) ≤ Real.cos (5375/2048) ∧ Real.cos (5375/2048) ≤ (-4346329529/5000000000)) ∧ ((4943448037/10000000000) ≤ Real.sin (5375/2048) ∧ Real.sin (5375/2048) ≤ (2471724019/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-1140408041/1250000000) ≤ Real.cos (2785/1024) ∧ Real.cos (2785/1024) ≤ (-9123264327/10000000000)) ∧ ((1023659123/2500000000) ≤ Real.sin (2785/1024) ∧ Real.sin (2785/1024) ≤ (4094636493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-9447466491/10000000000) ≤ Real.cos (2875/1024) ∧ Real.cos (2875/1024) ≤ (-944746649/1000000000)) ∧ ((3278014171/10000000000) ≤ Real.sin (2875/1024) ∧ Real.sin (2875/1024) ≤ (819503543/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-9681856777/10000000000) ≤ Real.cos (1479/512) ∧ Real.cos (1479/512) ≤ (-1210232097/1250000000)) ∧ ((500465757/2000000000) ≤ Real.sin (1479/512) ∧ Real.sin (1479/512) ≤ (1251164393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-2460620891/2500000000) ≤ Real.cos (3035/1024) ∧ Real.cos (3035/1024) ≤ (-9842483563/10000000000)) ∧ ((110494579/625000000) ≤ Real.sin (3035/1024) ∧ Real.sin (3035/1024) ≤ (353582653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-9942890001/10000000000) ≤ Real.cos (6215/2048) ∧ Real.cos (6215/2048) ≤ (-994289/1000000)) ∧ ((533605291/5000000000) ≤ Real.sin (6215/2048) ∧ Real.sin (6215/2048) ≤ (1067210583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-4995896203/5000000000) ≤ Real.cos (6351/2048) ∧ Real.cos (6351/2048) ≤ (-1998358481/2000000000)) ∧ ((405073489/10000000000) ≤ Real.sin (6351/2048) ∧ Real.sin (6351/2048) ≤ (40507349/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-1249698019/1250000000) ≤ Real.cos (6479/2048) ∧ Real.cos (6479/2048) ≤ (-9997584151/10000000000)) ∧ ((-4395959/200000000) ≤ Real.sin (6479/2048) ∧ Real.sin (6479/2048) ≤ (-219797949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (87/80) ≤ t) (h4 : t ≤ (699/640)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (699/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (790307/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (793821/1048576) := imul_nn (790307/1048576) (793821/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1547/2048) (1757/1048576) (by norm_num) hx2
  have hc2 : (7268674381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7291659133/10000000000) := cos_encl2 _ (1547/2048) (isub (7268674381/10000000000) (7291659133/10000000000) (imul_nn (3640080823/5000000000) (1820042967/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2297453/2000000000) (2297453/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (342169023/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1716946871/2500000000) := sin_encl2 _ (1547/2048) (iadd (342169023/500000000) (1716946871/2500000000) (imul_nn (6855579159/10000000000) (1371117757/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12198699/10000000000) (12198699/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5125830301/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1031196567/2000000000) := imul_nn (5125830301/10000000000) (1031196567/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2412957651/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4856260247/10000000000) := imul_nn (2412957651/5000000000) (4856260247/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15125830301/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3031196567/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2412957651/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4856260247/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1252671/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1258177/1048576) := imul_nn (1252671/1048576) (1258177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (613/512) (2753/1048576) (by norm_num) hx3
  have hc3 : (1812296287/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (367349367/1000000000) := cos_encl2 _ (613/512) (isub (1812296287/5000000000) (367349367/1000000000) (imul_nn (3649036833/10000000000) (3649049411/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24444259/10000000000) (24444259/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4650417633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4660014131/5000000000) := sin_encl2 _ (613/512) (iadd (4650417633/5000000000) (4660014131/5000000000) (imul_nn (9310415719/10000000000) (9310447809/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9580453/10000000000) (9580453/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2083697583/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2120893179/10000000000) := imul_nn (2083697583/10000000000) (2120893179/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1336710787/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1345230599/2500000000) := imul_nn (1336710787/2500000000) (1345230599/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (4302381971/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8638438007/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (203455169/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10237182643/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (790307/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (793821/524288) := imul_nn (790307/524288) (793821/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1547/1024) (1757/524288) (by norm_num) hx4
  have hc4 : (17710169/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (316816093/5000000000) := cos_encl2 _ (1547/1024) (isub (17710169/312500000) (316816093/5000000000) (imul_nn (600177111/10000000000) (600180483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33451703/10000000000) (33451703/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (19492003/19531250) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9983984253/10000000000) := sin_encl2 _ (1547/1024) (iadd (19492003/19531250) (9983984253/10000000000) (imul_nn (2495479217/2500000000) (9981972921/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-502833/2500000000) (502833/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (281832291/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (316816169/10000000000) := imul_nn (281832291/10000000000) (316816169/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4963002551/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4991993317/10000000000) := imul_nn (4963002551/10000000000) (4991993317/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (699654407/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17593692183/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15135761001/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (380729399/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (458753/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (460799/262144) := imul_nn (458753/262144) (460799/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (449/256) (1023/262144) (by norm_num) hx5
  have hc5 : (-929627881/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1782497993/10000000000) := cos_encl2 _ (449/256) (isub (-929627881/5000000000) (-1782497993/10000000000) (imul_py (-1820883811/10000000000) (-227608743/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38371951/10000000000) (38371951/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4912820461/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (245998189/250000000) := sin_encl2 _ (449/256) (iadd (4912820461/5000000000) (245998189/250000000) (imul_nn (2458186701/2500000000) (4916410839/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3552941/5000000000) (3552941/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-831484777/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-198040287/2500000000) := imul_px (-831484777/10000000000) (-198040287/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (218330989/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4400551091/10000000000) := imul_nn (218330989/500000000) (4400551091/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8329937699/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3360306207/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19502380781/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19629727051/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1021489/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025999/524288) := imul_nn (1021489/524288) (1025999/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3999/2048) (2255/524288) (by norm_num) hx6
  have hc6 : (-941550643/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1843170953/5000000000) := cos_encl2 _ (3999/2048) (isub (-941550643/2500000000) (-1843170953/5000000000) (imul_py (-3726289473/10000000000) (-745251001/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39913099/10000000000) (39913099/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (926369137/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (116197891/125000000) := sin_encl2 _ (3999/2048) (iadd (926369137/1000000000) (116197891/125000000) (imul_nn (9279718407/10000000000) (9279804243/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-16027037/10000000000) (16027037/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1537546267/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-186805723/1250000000) := imul_px (-1537546267/10000000000) (-186805723/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3755507457/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (151800339/400000000) := imul_nn (3755507457/10000000000) (151800339/400000000) hp6 hs6 (by norm_num)
  have hS6 : (15122329131/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15307085251/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11628944119/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11712367763/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1109347/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1114269/524288) := imul_nn (1109347/524288) (1114269/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4343/2048) (2461/524288) (by norm_num) hx7
  have hc7 : (-5265267139/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-259258273/500000000) := cos_encl2 _ (4343/2048) (isub (-5265267139/10000000000) (-259258273/500000000) (imul_py (-5225245083/10000000000) (-1306296879/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5002757/1250000000) (5002757/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8501621501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4275384939/5000000000) := sin_encl2 _ (4343/2048) (iadd (8501621501/10000000000) (4275384939/5000000000) (imul_nn (8526148723/10000000000) (266445083/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-12263611/5000000000) (12263611/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-31095073/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-388993417/2000000000) := imul_px (-31095073/156250000) (-388993417/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (637795423/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (807972113/2500000000) := imul_nn (637795423/2000000000) (807972113/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (13132244459/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6681059083/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26446865353/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13328311989/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2370921/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2381463/1048576) := imul_nn (2370921/1048576) (2381463/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4641/2048) (5271/1048576) (by norm_num) hx8
  have hc8 : (-6444886907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3183804531/5000000000) := cos_encl2 _ (4641/2048) (isub (-6444886907/10000000000) (-3183804531/5000000000) (imul_py (-1281257691/2000000000) (-3203103757/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-9649613/2500000000) (9649613/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1529241329/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (60239923/78125000) := sin_encl2 _ (4641/2048) (iadd (1529241329/2000000000) (60239923/78125000) (imul_nn (7678409887/10000000000) (3839253451/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16101621/5000000000) (16101621/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-113930627/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-4361477/19531250) := imul_px (-113930627/500000000) (-4361477/19531250) hp8 hc8 (by norm_num)
  have hi8 : (1340735753/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1363074409/5000000000) := imul_nn (1340735753/5000000000) (1363074409/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10853631919/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5564520971/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29128336859/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7345693199/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2505343/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2516353/1048576) := imul_nn (2505343/1048576) (2516353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (613/256) (5505/1048576) (by norm_num) hx9
  have hc9 : (-1843140131/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3650556863/5000000000) := cos_encl2 _ (613/256) (isub (-1843140131/2500000000) (-3650556863/5000000000) (imul_py (-7336887681/10000000000) (-7336786569/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-35672843/10000000000) (35672843/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6756244683/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6833375311/10000000000) := sin_encl2 _ (613/256) (iadd (6756244683/10000000000) (6833375311/10000000000) (imul_nn (849345397/1250000000) (3397428409/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-38518493/10000000000) (38518493/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2457521347/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2412904553/10000000000) := imul_px (-2457521347/10000000000) (-2412904553/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2232833807/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2277792857/10000000000) := imul_nn (2232833807/10000000000) (2277792857/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2099027643/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8716137389/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15680585333/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31660565653/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2625319/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2637017/1048576) := imul_nn (2625319/1048576) (2637017/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5139/2048) (5849/1048576) (by norm_num) hx10
  have hc10 : (-2024894979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-803352041/1000000000) := cos_encl2 _ (5139/2048) (isub (-2024894979/2500000000) (-803352041/1000000000) (imul_py (-8066612911/10000000000) (-1613297483/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6593401/2000000000) (6593401/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5865052267/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1488784003/2500000000) := sin_encl2 _ (5139/2048) (iadd (5865052267/10000000000) (1488784003/2500000000) (imul_nn (2955024083/5000000000) (5910140113/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-44995899/10000000000) (44995899/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2561313253/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-503534787/2000000000) := imul_px (-2561313253/10000000000) (-503534787/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (459521121/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1883180233/10000000000) := imul_nn (459521121/2500000000) (1883180233/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5834797319/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3099231727/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (663985103/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16771872943/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1367139/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1373085/524288) := imul_nn (1367139/524288) (1373085/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (669/256) (2973/524288) (by norm_num) hx11
  have hc11 : (-8665178671/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-860787211/1000000000) := cos_encl2 _ (669/256) (isub (-8665178671/10000000000) (-860787211/1000000000) (imul_py (-8636594819/10000000000) (-4318227981/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7145963/2500000000) (7145963/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (311981351/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1017946221/2000000000) := sin_encl2 _ (669/256) (iadd (311981351/625000000) (1017946221/2000000000) (imul_nn (2520337919/5000000000) (5040756883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24487111/5000000000) (24487111/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2612650729/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-642793309/2500000000) := imul_px (-2612650729/10000000000) (-642793309/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (745511169/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (153461229/1000000000) := imul_nn (745511169/5000000000) (153461229/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (322214659/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1813645109/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2168142343/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1096198693/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2833285/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2845819/1048576) := imul_nn (2833285/1048576) (2845819/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2773/1024) (6267/1048576) (by norm_num) hx12
  have hc12 : (-9099764579/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9049383279/10000000000) := cos_encl2 _ (2773/1024) (isub (-9099764579/10000000000) (-9049383279/10000000000) (imul_py (-1134331871/1250000000) (-907449289/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-25109611/10000000000) (25109611/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4146954827/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4255502429/10000000000) := sin_encl2 _ (2773/1024) (iadd (4146954827/10000000000) (4255502429/10000000000) (imul_nn (4201191109/10000000000) (4201266147/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27118141/5000000000) (27118141/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-525375469/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2587096209/10000000000) := imul_px (-525375469/2000000000) (-2587096209/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (592779131/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (307114619/2500000000) := imul_nn (592779131/5000000000) (307114619/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (119053849/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1040194009/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (143503343/40000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (9076704163/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2924879/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2937521/1048576) := imul_nn (2924879/1048576) (2937521/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5725/2048) (6321/1048576) (by norm_num) hx13
  have hc13 : (-9427202939/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4693061853/5000000000) := cos_encl2 _ (5725/2048) (isub (-9427202939/10000000000) (-4693061853/5000000000) (imul_py (-9406748781/10000000000) (-1175822233/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-10227079/5000000000) (10227079/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1668162707/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (344979813/1000000000) := sin_encl2 _ (5725/2048) (iadd (1668162707/5000000000) (344979813/1000000000) (imul_nn (1696515473/5000000000) (1696546299/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-14176383/2500000000) (14176383/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2614637063/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2577288299/10000000000) := imul_px (-2614637063/10000000000) (-2577288299/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (916104743/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (239200591/2500000000) := imul_nn (916104743/10000000000) (239200591/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1009683909/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-153709429/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36791940493/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4657952377/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3009001/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3022359/1048576) := imul_nn (3009001/1048576) (3022359/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2945/1024) (6679/1048576) (by norm_num) hx14
  have hc14 : (-2416507499/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4816196707/5000000000) := cos_encl2 _ (2945/1024) (isub (-2416507499/2500000000) (-4816196707/5000000000) (imul_py (-4824654789/5000000000) (-1206139229/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-8360209/5000000000) (8360209/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1281761313/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2686500187/10000000000) := sin_encl2 _ (2945/1024) (iadd (1281761313/5000000000) (2686500187/10000000000) (imul_nn (131249239/500000000) (2625038033/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-30731077/5000000000) (30731077/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1291678287/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-318495219/1250000000) := imul_px (-1291678287/5000000000) (-318495219/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (678103283/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (179499441/2500000000) := imul_nn (678103283/10000000000) (179499441/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-575340549/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2042528021/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (292734717/78125000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1899080839/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (771921/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (775343/262144) := imul_nn (771921/262144) (775343/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1511/512) (1711/262144) (by norm_num) hx15
  have hc15 : (-4915800247/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9806683959/10000000000) := cos_encl2 _ (1511/512) (isub (-4915800247/5000000000) (-9806683959/10000000000) (imul_py (-1963849361/2000000000) (-613689853/625000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-12353689/10000000000) (12353689/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (914295413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1956810551/10000000000) := sin_encl2 _ (1511/512) (iadd (914295413/5000000000) (1956810551/10000000000) (imul_nn (189268053/1000000000) (1892720847/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-8011213/1250000000) (8011213/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-634627443/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1252714827/5000000000) := imul_px (-634627443/2500000000) (-1252714827/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (467171747/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (505246599/10000000000) := imul_nn (467171747/10000000000) (505246599/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1785308541/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-102976339/156250000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (37937215523/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38486863379/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (790307/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (793821/262144) := imul_nn (790307/262144) (793821/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1547/512) (1757/262144) (by norm_num) hx16
  have hc16 : (-4967993751/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4959851429/5000000000) := cos_encl2 _ (1547/512) (isub (-4967993751/5000000000) (-4959851429/5000000000) (imul_py (-4963978339/5000000000) (-4963866841/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1003853/1250000000) (1003853/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (226325757/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1264738433/10000000000) := sin_encl2 _ (1547/512) (iadd (226325757/2000000000) (1264738433/10000000000) (imul_nn (149771269/1250000000) (599098533/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66541367/10000000000) (66541367/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-124199903/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2453210797/10000000000) := imul_px (-124199903/500000000) (-2453210797/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (279859587/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (7904619/250000000) := imul_nn (279859587/10000000000) (7904619/250000000) hp16 hs16 (by norm_num)
  have hS16 : (-300788507/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-9043696493/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3821707511/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (38803048139/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3230787/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3244989/1048576) := imul_nn (3230787/1048576) (3244989/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1581/512) (7101/1048576) (by norm_num) hx17
  have hc17 : (-4994609451/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1247714997/1250000000) := cos_encl2 _ (1581/512) (isub (-4994609451/5000000000) (-1247714997/1250000000) (imul_py (-4992791963/5000000000) (-1248169369/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-113593/312500000) (113593/312500000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (469127107/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (604384991/10000000000) := sin_encl2 _ (1581/512) (iadd (469127107/10000000000) (604384991/10000000000) (imul_nn (268374947/5000000000) (134190551/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-67622787/10000000000) (67622787/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1211371449/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2394276021/10000000000) := imul_px (-1211371449/5000000000) (-2394276021/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (112527679/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (7329249/500000000) := imul_nn (112527679/10000000000) (7329249/500000000) hp17 hs17 (by norm_num)
  have hS17 : (-6023987561/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-5718986257/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (38329602789/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (38949633119/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (1418576669/2500000000) (6023987561/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (41683443033/10000000000) (42540302423/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-20593314633/5000000000) (-40702692357/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (6171120443/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (7861597627/10000000000) := iadd (6171120443/10000000000) (7861597627/10000000000) (iadd (47357749709/10000000000) (758817031/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13158647829/10000000000) (-3109698777/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-243435207/125000000) (-19015076383/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (1912970543/10000000000) (124597233/500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1682241947/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (5123050909/10000000000) := isub (1682241947/5000000000) (5123050909/10000000000) (isub (2928214277/5000000000) (1759005363/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6171120443/10000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1682241947/5000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (1/2) (129/256) (699/640) (4069075/16777216) (6171120443/10000000000) (1682241947/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (87/80) ≤ t) (h4 : t ≤ (699/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (699/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (790307/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (793821/1048576) := imul_nn (790307/1048576) (793821/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1547/2048) (1757/1048576) (by norm_num) hx2
  have hc2 : (7268674381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7291659133/10000000000) := cos_encl2 _ (1547/2048) (isub (7268674381/10000000000) (7291659133/10000000000) (imul_nn (3640080823/5000000000) (1820042967/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2297453/2000000000) (2297453/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (342169023/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1716946871/2500000000) := sin_encl2 _ (1547/2048) (iadd (342169023/500000000) (1716946871/2500000000) (imul_nn (6855579159/10000000000) (1371117757/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12198699/10000000000) (12198699/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (9984317/19531250) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5142041199/10000000000) := imul_nn (9984317/19531250) (5142041199/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4812866261/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4843129053/10000000000) := imul_nn (4812866261/10000000000) (4843129053/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (29515567/19531250) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15142041199/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4812866261/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4843129053/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3 : (1252671/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1258177/1048576) := imul_nn (1252671/1048576) (1258177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (613/512) (2753/1048576) (by norm_num) hx3
  have hc3 : (1812296287/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (367349367/1000000000) := cos_encl2 _ (613/512) (isub (1812296287/5000000000) (367349367/1000000000) (imul_nn (3649036833/10000000000) (3649049411/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24444259/10000000000) (24444259/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4650417633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4660014131/5000000000) := sin_encl2 _ (613/512) (iadd (4650417633/5000000000) (4660014131/5000000000) (imul_nn (9310415719/10000000000) (9310447809/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9580453/10000000000) (9580453/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (207477481/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (211181083/1000000000) := imul_nn (207477481/1000000000) (211181083/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (5323946989/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (20929217/39062500) := imul_nn (5323946989/10000000000) (20929217/39062500) hp3 hs3 (by norm_num)
  have hS3 : (8593372557/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17253852029/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (40547253/40000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2040201721/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4 : (790307/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (793821/524288) := imul_nn (790307/524288) (793821/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1547/1024) (1757/524288) (by norm_num) hx4
  have hc4 : (17710169/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (316816093/5000000000) := cos_encl2 _ (1547/1024) (isub (17710169/312500000) (316816093/5000000000) (imul_nn (600177111/10000000000) (600180483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33451703/10000000000) (33451703/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (19492003/19531250) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9983984253/10000000000) := sin_encl2 _ (1547/1024) (iadd (19492003/19531250) (9983984253/10000000000) (imul_nn (2495479217/2500000000) (9981972921/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-502833/2500000000) (502833/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (17519391/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (39388149/1250000000) := imul_nn (17519391/625000000) (39388149/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4936199857/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (310314617/625000000) := imul_nn (4936199857/10000000000) (310314617/625000000) hp4 hs4 (by norm_num)
  have hS4 : (1746705537/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17568957221/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15073013107/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15166042477/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5 : (458753/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (460799/262144) := imul_nn (458753/262144) (460799/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (449/256) (1023/262144) (by norm_num) hx5
  have hc5 : (-929627881/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1782497993/10000000000) := cos_encl2 _ (449/256) (isub (-929627881/5000000000) (-1782497993/10000000000) (imul_py (-1820883811/10000000000) (-227608743/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38371951/10000000000) (38371951/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4912820461/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (245998189/250000000) := sin_encl2 _ (449/256) (iadd (4912820461/5000000000) (245998189/250000000) (imul_nn (2458186701/2500000000) (4916410839/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3552941/5000000000) (3552941/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-33050947/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-78719663/1000000000) := imul_px (-33050947/400000000) (-78719663/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (4339253933/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (546621481/1250000000) := imul_nn (4339253933/10000000000) (546621481/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (3328156339/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16781760591/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (121326669/62500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (781560573/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6 : (1021489/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025999/524288) := imul_nn (1021489/524288) (1025999/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3999/2048) (2255/524288) (by norm_num) hx6
  have hc6 : (-941550643/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1843170953/5000000000) := cos_encl2 _ (3999/2048) (isub (-941550643/2500000000) (-1843170953/5000000000) (imul_py (-3726289473/10000000000) (-745251001/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39913099/10000000000) (39913099/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (926369137/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (116197891/125000000) := sin_encl2 _ (3999/2048) (iadd (926369137/1000000000) (116197891/125000000) (imul_nn (9279718407/10000000000) (9279804243/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-16027037/10000000000) (16027037/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-763411241/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-9275141/62500000) := imul_px (-763411241/5000000000) (-9275141/62500000) hp6 hc6 (by norm_num)
  have hi6 : (466164267/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (942134943/2500000000) := imul_nn (466164267/1250000000) (942134943/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (15113959213/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15297738031/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2892697647/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23307554097/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7 : (1109347/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1114269/524288) := imul_nn (1109347/524288) (1114269/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4343/2048) (2461/524288) (by norm_num) hx7
  have hc7 : (-5265267139/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-259258273/500000000) := cos_encl2 _ (4343/2048) (isub (-5265267139/10000000000) (-259258273/500000000) (imul_py (-5225245083/10000000000) (-1306296879/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5002757/1250000000) (5002757/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8501621501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4275384939/5000000000) := sin_encl2 _ (4343/2048) (iadd (8501621501/10000000000) (4275384939/5000000000) (imul_nn (8526148723/10000000000) (266445083/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-12263611/5000000000) (12263611/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1975014973/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-965119571/5000000000) := imul_px (-1975014973/10000000000) (-965119571/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3164829111/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (320741533/1000000000) := imul_nn (3164829111/10000000000) (320741533/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (164236803/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13367498889/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26306410287/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26514969427/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8 : (2370921/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2381463/1048576) := imul_nn (2370921/1048576) (2381463/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4641/2048) (5271/1048576) (by norm_num) hx8
  have hc8 : (-6444886907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3183804531/5000000000) := cos_encl2 _ (4641/2048) (isub (-6444886907/10000000000) (-3183804531/5000000000) (imul_py (-1281257691/2000000000) (-3203103757/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-9649613/2500000000) (9649613/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1529241329/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (60239923/78125000) := sin_encl2 _ (4641/2048) (iadd (1529241329/2000000000) (60239923/78125000) (imul_nn (7678409887/10000000000) (3839253451/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16101621/5000000000) (16101621/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2260178949/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2215010543/10000000000) := imul_px (-2260178949/10000000000) (-2215010543/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2659778289/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1352047367/5000000000) := imul_nn (2659778289/10000000000) (1352047367/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10878765291/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5576244173/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (905193393/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29219064161/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9 : (2505343/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2516353/1048576) := imul_nn (2505343/1048576) (2516353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (613/256) (5505/1048576) (by norm_num) hx9
  have hc9 : (-1843140131/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3650556863/5000000000) := cos_encl2 _ (613/256) (isub (-1843140131/2500000000) (-3650556863/5000000000) (imul_py (-7336887681/10000000000) (-7336786569/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-35672843/10000000000) (35672843/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6756244683/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6833375311/10000000000) := sin_encl2 _ (613/256) (iadd (6756244683/10000000000) (6833375311/10000000000) (imul_nn (849345397/1250000000) (3397428409/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-38518493/10000000000) (38518493/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2436518807/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-478456707/2000000000) := imul_px (-2436518807/10000000000) (-478456707/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1106875849/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2258326317/10000000000) := imul_nn (1106875849/5000000000) (2258326317/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2110561621/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8760204811/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15589970137/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15738695239/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10 : (2625319/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2637017/1048576) := imul_nn (2625319/1048576) (2637017/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5139/2048) (5849/1048576) (by norm_num) hx10
  have hc10 : (-2024894979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-803352041/1000000000) := cos_encl2 _ (5139/2048) (isub (-2024894979/2500000000) (-803352041/1000000000) (imul_py (-8066612911/10000000000) (-1613297483/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6593401/2000000000) (6593401/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5865052267/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1488784003/2500000000) := sin_encl2 _ (5139/2048) (iadd (5865052267/10000000000) (1488784003/2500000000) (imul_nn (2955024083/5000000000) (5910140113/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-44995899/10000000000) (44995899/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2538379141/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1247564949/5000000000) := imul_px (-2538379141/10000000000) (-1247564949/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1821625703/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (933159077/5000000000) := imul_nn (1821625703/10000000000) (933159077/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (5903867343/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6265074913/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33001565977/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4167963579/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11 : (1367139/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1373085/524288) := imul_nn (1367139/524288) (1373085/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (669/256) (2973/524288) (by norm_num) hx11
  have hc11 : (-8665178671/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-860787211/1000000000) := cos_encl2 _ (669/256) (isub (-8665178671/10000000000) (-860787211/1000000000) (imul_py (-8636594819/10000000000) (-4318227981/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7145963/2500000000) (7145963/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (311981351/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1017946221/2000000000) := sin_encl2 _ (669/256) (iadd (311981351/625000000) (1017946221/2000000000) (imul_nn (2520337919/5000000000) (5040756883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24487111/5000000000) (24487111/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2588293301/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2547201619/10000000000) := imul_px (-2588293301/10000000000) (-2547201619/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (738560603/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (304061057/2000000000) := imul_nn (738560603/5000000000) (304061057/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1657787021/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1858936647/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34478687183/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34864013917/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12 : (2833285/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2845819/1048576) := imul_nn (2833285/1048576) (2845819/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2773/1024) (6267/1048576) (by norm_num) hx12
  have hc12 : (-9099764579/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9049383279/10000000000) := cos_encl2 _ (2773/1024) (isub (-9099764579/10000000000) (-9049383279/10000000000) (imul_py (-1134331871/1250000000) (-907449289/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-25109611/10000000000) (25109611/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4146954827/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4255502429/10000000000) := sin_encl2 _ (2773/1024) (iadd (4146954827/10000000000) (4255502429/10000000000) (imul_nn (4201191109/10000000000) (4201266147/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27118141/5000000000) (27118141/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1300751127/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2562105411/10000000000) := imul_px (-1300751127/5000000000) (-2562105411/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1174106021/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1216591821/10000000000) := imul_nn (1174106021/10000000000) (1216591821/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (178517947/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1155767883/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8913198301/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18040302869/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13 : (2924879/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2937521/1048576) := imul_nn (2924879/1048576) (2937521/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5725/2048) (6321/1048576) (by norm_num) hx13
  have hc13 : (-9427202939/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4693061853/5000000000) := cos_encl2 _ (5725/2048) (isub (-9427202939/10000000000) (-4693061853/5000000000) (imul_py (-9406748781/10000000000) (-1175822233/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-10227079/5000000000) (10227079/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1668162707/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (344979813/1000000000) := sin_encl2 _ (5725/2048) (iadd (1668162707/5000000000) (344979813/1000000000) (imul_nn (1696515473/5000000000) (1696546299/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-14176383/2500000000) (14176383/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-80892839/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-318949337/1250000000) := imul_px (-80892839/312500000) (-318949337/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (226742969/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (118407959/1250000000) := imul_nn (226742969/2500000000) (118407959/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-93724953/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1395826813/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (913994127/250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3702786941/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14 : (3009001/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3022359/1048576) := imul_nn (3009001/1048576) (3022359/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2945/1024) (6679/1048576) (by norm_num) hx14
  have hc14 : (-2416507499/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4816196707/5000000000) := cos_encl2 _ (2945/1024) (isub (-2416507499/2500000000) (-4816196707/5000000000) (imul_py (-4824654789/5000000000) (-1206139229/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-8360209/5000000000) (8360209/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1281761313/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2686500187/10000000000) := sin_encl2 _ (2945/1024) (iadd (1281761313/5000000000) (2686500187/10000000000) (imul_nn (131249239/500000000) (2625038033/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-30731077/5000000000) (30731077/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1278431093/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-126091499/500000000) := imul_px (-1278431093/5000000000) (-126091499/500000000) hp14 hc14 (by norm_num)
  have hi14 : (671148689/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (710634123/10000000000) := imul_nn (671148689/10000000000) (710634123/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2215680623/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3917656793/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37230913769/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37738503533/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp74 rp75 h1 h2
  have hx15 : (771921/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (775343/262144) := imul_nn (771921/262144) (775343/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1511/512) (1711/262144) (by norm_num) hx15
  have hc15 : (-4915800247/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9806683959/10000000000) := cos_encl2 _ (1511/512) (isub (-4915800247/5000000000) (-9806683959/10000000000) (imul_py (-1963849361/2000000000) (-613689853/625000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-12353689/10000000000) (12353689/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (914295413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1956810551/10000000000) := sin_encl2 _ (1511/512) (iadd (914295413/5000000000) (1956810551/10000000000) (imul_nn (189268053/1000000000) (1892720847/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-8011213/1250000000) (8011213/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2511798307/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-154941617/625000000) := imul_px (-2511798307/10000000000) (-154941617/625000000) hp15 hc15 (by norm_num)
  have hi15 : (231127929/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (249965071/5000000000) := imul_nn (231127929/5000000000) (249965071/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-6943159553/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1279344533/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (37693169627/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1529537347/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (393548367/1250000000) (172222903/500000000) hM hS15 (by norm_num)
  have e2 := imul_nn (40991321969/10000000000) (522044241/125000000) hT hI15 (by norm_num)
  have e3 := icmul (-7535394921/2000000000) (-464824851/125000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (64627343/100000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (401100463/500000000) := iadd (64627343/100000000) (401100463/500000000) (iadd (8827941781/2000000000) (2260399867/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-303329283/400000000) (-3478217949/5000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-4742461989/2500000000) (-742084277/400000000) hM hI15 (by norm_num)
  have f3 := icmul (693383787/1000000000) (749895213/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (21687017/62500000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1269893547/2500000000) := isub (21687017/62500000) (1269893547/2500000000) (isub (219377497/200000000) (6006706029/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (64627343/100000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (21687017/62500000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (129/256) (65/128) (699/640) (4286279/16777216) (64627343/100000000) (21687017/62500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (699/640) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (699/640) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (198455/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199369/262144) := imul_nn (198455/262144) (199369/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (777/1024) (457/262144) (by norm_num) hx2
  have hc2 : (7244691399/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1817172993/2500000000) := cos_encl2 _ (777/1024) (isub (7244691399/10000000000) (1817172993/2500000000) (imul_nn (7256686171/10000000000) (18141743/25000000) pt76.1 hd2.1 (by norm_num)) (imul_px (-2998693/2500000000) (2998693/2500000000) pt76.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6867770913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3446541407/5000000000) := sin_encl2 _ (777/1024) (iadd (6867770913/10000000000) (3446541407/5000000000) (imul_nn (1376084327/2000000000) (1720108023/2500000000) pt76.2 hd2.1 (by norm_num)) (imul_px (-6325361/5000000000) (6325361/5000000000) pt76.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (510891763/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1284935649/2500000000) := imul_nn (510891763/1000000000) (1284935649/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4843115319/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4874146751/10000000000) := imul_nn (4843115319/10000000000) (4874146751/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1510891763/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3784935649/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4843115319/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4874146751/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (19659/16384) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (19749/16384) := imul_nn (19659/16384) (19749/16384) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2463/2048) (45/16384) (by norm_num) hx3
  have hc3 : (3573350781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3624615099/10000000000) := cos_encl2 _ (2463/2048) (isub (3573350781/10000000000) (3624615099/10000000000) (imul_nn (449872019/1250000000) (112468429/312500000) pt77.1 hd3.1 (by norm_num)) (imul_px (-25625371/10000000000) (25625371/10000000000) pt77.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9319992691/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4669898863/5000000000) := sin_encl2 _ (2463/2048) (iadd (9319992691/10000000000) (4669898863/5000000000) (imul_nn (2332469403/2500000000) (1865982561/2000000000) pt77.2 hd3.1 (by norm_num)) (imul_px (-9884921/10000000000) (9884921/10000000000) pt77.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2054239817/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1046336557/5000000000) := imul_nn (2054239817/10000000000) (1046336557/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (214314253/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1078467261/2000000000) := imul_nn (214314253/400000000) (1078467261/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (17163157447/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1723241571/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2550242911/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (641655191/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1587641/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1594951/1048576) := imul_nn (1587641/1048576) (1594951/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (777/512) (3655/1048576) (by norm_num) hx4
  have hc4 : (497120167/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (70842287/1250000000) := cos_encl2 _ (777/512) (isub (497120167/10000000000) (70842287/1250000000) (imul_nn (106385523/2000000000) (16622839/312500000) pt78.1 hd4.1 (by norm_num)) (imul_px (-4350931/1250000000) (4350931/1250000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983927651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993848299/5000000000) := sin_encl2 _ (777/512) (iadd (9983927651/10000000000) (4993848299/5000000000) (imul_nn (312055681/312500000) (9985842457/10000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-1854141/10000000000) (1854141/10000000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (61804409/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1106911/39062500) := imul_nn (61804409/2500000000) (1106911/39062500) hp4 hc4 (by norm_num)
  have hi4 : (4965002747/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (499384949/1000000000) := imul_nn (4965002747/10000000000) (499384949/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (17410375083/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8757892463/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15165974391/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7630166273/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1843195/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1851397/1048576) := imul_nn (1843195/1048576) (1851397/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (451/256) (4101/1048576) (by norm_num) hx5
  have hc5 : (-1936045917/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232404041/1250000000) := cos_encl2 _ (451/256) (isub (-1936045917/10000000000) (-232404041/1250000000) (imul_py (-94882319/500000000) (-379526373/2000000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-38399537/10000000000) (38399537/10000000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4905399637/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4912858913/5000000000) := sin_encl2 _ (451/256) (iadd (4905399637/5000000000) (4912858913/5000000000) (imul_nn (2454555251/2500000000) (306821753/312500000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-742173/1000000000) (742173/1000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-108228299/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-413131353/5000000000) := imul_px (-108228299/1250000000) (-413131353/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4360023993/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2197098151/5000000000) := imul_nn (4360023993/10000000000) (2197098151/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16544548691/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (834476111/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1220374899/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1228408053/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2051579/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2060805/1048576) := imul_nn (2051579/1048576) (2060805/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (251/128) (4613/1048576) (by norm_num) hx6
  have hc6 : (-1921938499/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3762465873/10000000000) := cos_encl2 _ (251/128) (isub (-1921938499/5000000000) (-3762465873/10000000000) (imul_py (-1901594919/5000000000) (-3803153033/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-1017179/250000000) (1017179/250000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (576983307/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1853057031/2000000000) := sin_encl2 _ (251/128) (iadd (576983307/625000000) (1853057031/2000000000) (imul_nn (2312116071/2500000000) (9248553783/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-4182843/2500000000) (4182843/2500000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1569256729/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-762653249/5000000000) := imul_px (-1569256729/10000000000) (-762653249/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1871275737/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (945634517/2500000000) := imul_nn (1871275737/5000000000) (945634517/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (7487645981/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7582107861/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11634274929/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5859266729/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2228537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2238151/1048576) := imul_nn (2228537/1048576) (2238151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2181/1024) (4807/1048576) (by norm_num) hx7
  have hc7 : (-5342983019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-263260059/500000000) := cos_encl2 _ (2181/1024) (isub (-5342983019/10000000000) (-263260059/500000000) (imul_py (-165753749/312500000) (-5304064231/10000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-38863051/10000000000) (38863051/10000000000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8452995211/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8501715781/10000000000) := sin_encl2 _ (2181/1024) (iadd (8452995211/10000000000) (8501715781/10000000000) (imul_nn (1695462191/2000000000) (8477400037/10000000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-759867/312500000) (759867/312500000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-80778341/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1974988661/10000000000) := imul_px (-80778341/400000000) (-1974988661/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (634147457/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3213347739/10000000000) := imul_nn (634147457/2000000000) (3213347739/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12955833437/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13189227061/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26439287143/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5330082931/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (595295/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (597921/262144) := imul_nn (595295/262144) (597921/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4661/2048) (1313/262144) (by norm_num) hx8
  have hc8 : (-6519111347/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6442741773/10000000000) := cos_encl2 _ (4661/2048) (isub (-6519111347/10000000000) (-6442741773/10000000000) (imul_py (-810120901/1250000000) (-810110739/1250000000) pt82.1 hd8.1 (by norm_num)) (imul_px (-38144139/10000000000) (38144139/10000000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (14810593/19531250) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3824020777/5000000000) := sin_encl2 _ (4661/2048) (iadd (14810593/19531250) (3824020777/5000000000) (imul_nn (7615484821/10000000000) (7615580349/10000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-6492241/2000000000) (6492241/2000000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2304854853/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2259424743/10000000000) := imul_px (-2304854853/10000000000) (-2259424743/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2659313657/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2703992117/10000000000) := imul_nn (2659313657/10000000000) (2703992117/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1331372323/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5464901159/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (36373251/12500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7338601693/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2516047/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2527153/1048576) := imul_nn (2516047/1048576) (2527153/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4925/2048) (5553/1048576) (by norm_num) hx9
  have hc9 : (-1860439543/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7370487129/10000000000) := cos_encl2 _ (4925/2048) (isub (-1860439543/2500000000) (-7370487129/10000000000) (imul_py (-3703087289/5000000000) (-7406070723/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_px (-17791797/5000000000) (17791797/5000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (667995367/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3379245221/5000000000) := sin_encl2 _ (4925/2048) (iadd (667995367/1000000000) (3379245221/5000000000) (imul_nn (1343834989/2000000000) (6719269167/10000000000) pt83.2 hd9.1 (by norm_num)) (imul_nx (-1568851/400000000) (1568851/400000000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2480587241/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-304478923/1250000000) := imul_px (-2480587241/10000000000) (-304478923/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (2207620813/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1126415611/5000000000) := imul_nn (2207620813/10000000000) (1126415611/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8170391343/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4246985467/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31306221613/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15803618997/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1318265/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1324167/524288) := imul_nn (1318265/524288) (1324167/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5161/2048) (2951/524288) (by norm_num) hx10
  have hc10 : (-8162410193/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-202418231/250000000) := cos_encl2 _ (5161/2048) (isub (-8162410193/10000000000) (-202418231/250000000) (imul_py (-4064817053/5000000000) (-8129505327/10000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-32776087/10000000000) (32776087/10000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (722162141/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5868906059/10000000000) := sin_encl2 _ (5161/2048) (iadd (722162141/1250000000) (5868906059/10000000000) (imul_nn (363940967/625000000) (1164629543/2000000000) pt84.2 hd10.1 (by norm_num)) (imul_nx (-5719793/1250000000) (5719793/1250000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-129059097/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-317185417/1250000000) := imul_px (-129059097/500000000) (-317185417/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (905291183/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (371182383/2000000000) := imul_nn (905291183/5000000000) (371182383/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (5589209403/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2978243799/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33116803979/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33463149909/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (686511/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (689489/262144) := imul_nn (686511/262144) (689489/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5375/2048) (1489/262144) (by norm_num) hx11
  have hc11 : (-8720738261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2166109907/2500000000) := cos_encl2 _ (5375/2048) (isub (-8720738261/10000000000) (-2166109907/2500000000) (imul_py (-8692659059/10000000000) (-869251883/1000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-14039601/5000000000) (14039601/5000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2446996627/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2496411537/5000000000) := sin_encl2 _ (5375/2048) (iadd (2446996627/5000000000) (2496411537/5000000000) (imul_nn (494336829/1000000000) (2471724019/5000000000) pt85.2 hd11.1 (by norm_num)) (imul_nx (-12343759/2500000000) (12343759/2500000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2629402583/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1294034983/5000000000) := imul_px (-2629402583/10000000000) (-1294034983/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1461836829/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (5880443/39062500) := imul_nn (1461836829/10000000000) (5880443/39062500) hp11 hs11 (by norm_num)
  have hS11 : (147990341/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (105263051/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4322330101/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34968543317/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2845647/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2858033/1048576) := imul_nn (2845647/1048576) (2858033/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2785/1024) (6193/1048576) (by norm_num) hx12
  have hc12 : (-4573723841/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9098921853/10000000000) := cos_encl2 _ (2785/1024) (isub (-4573723841/5000000000) (-9098921853/10000000000) (imul_py (-1140408041/1250000000) (-9123105207/10000000000) pt86.1 hd12.1 (by norm_num)) (imul_px (-12091677/5000000000) (12091677/5000000000) pt86.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4040682119/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4148519451/10000000000) := sin_encl2 _ (2785/1024) (iadd (4040682119/10000000000) (4148519451/10000000000) (imul_nn (4094565077/10000000000) (4094636493/10000000000) pt86.2 hd12.1 (by norm_num)) (imul_nx (-26941479/5000000000) (26941479/5000000000) pt86.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-66016057/250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2601258617/10000000000) := imul_px (-66016057/250000000) (-2601258617/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1155176333/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (299393783/2500000000) := imul_nn (1155176333/10000000000) (299393783/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (15958227/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (153431803/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35733817141/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36166118449/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1468743/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1475257/524288) := imul_nn (1468743/524288) (1475257/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2875/1024) (3257/524288) (by norm_num) hx13
  have hc13 : (-2366957571/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9426920399/10000000000) := cos_encl2 _ (2875/1024) (isub (-2366957571/2500000000) (-9426920399/10000000000) (imul_py (-9447466491/10000000000) (-295227631/312500000) pt87.1 hd13.1 (by norm_num)) (imul_px (-20363793/10000000000) (20363793/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (40240763/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (66734081/200000000) := sin_encl2 _ (2875/1024) (iadd (40240763/125000000) (66734081/200000000) (imul_nn (1638975459/5000000000) (819503543/2500000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-29344939/5000000000) (29344939/5000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2625905067/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2588490457/10000000000) := imul_px (-2625905067/10000000000) (-2588490457/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (220990157/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (925435693/10000000000) := imul_nn (220990157/2500000000) (925435693/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2306740527/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-910665721/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36617777769/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18545777071/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1511179/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1517813/524288) := imul_nn (1511179/524288) (1517813/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1479/512) (3317/524288) (by norm_num) hx14
  have hc14 : (-48488441/50000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4832915793/5000000000) := cos_encl2 _ (1479/512) (isub (-48488441/50000000) (-4832915793/5000000000) (imul_py (-9681856777/10000000000) (-9681663009/10000000000) pt88.1 hd14.1 (by norm_num)) (imul_px (-15831423/10000000000) (15831423/10000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1220512369/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (80111961/312500000) := sin_encl2 _ (1479/512) (iadd (1220512369/5000000000) (80111961/312500000) (imul_nn (156392419/625000000) (1251164393/5000000000) pt88.2 hd14.1 (by norm_num)) (imul_nx (-30626983/5000000000) (30626983/5000000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2591817589/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2556806821/10000000000) := imul_px (-2591817589/10000000000) (-2556806821/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (645700129/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (17128667/250000000) := imul_nn (645700129/10000000000) (17128667/250000000) hp14 hs14 (by norm_num)
  have hS14 : (-1224639529/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4378138263/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18631738949/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18888350411/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3100997/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3114683/1048576) := imul_nn (3100997/1048576) (3114683/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3035/1024) (6843/1048576) (by norm_num) hx15
  have hc15 : (-1970804191/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9830736583/10000000000) := cos_encl2 _ (3035/1024) (isub (-1970804191/2000000000) (-9830736583/10000000000) (imul_py (-2460620891/2500000000) (-4921136987/5000000000) pt89.1 hd15.1 (by norm_num)) (imul_px (-11537391/10000000000) (11537391/10000000000) pt89.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (851821817/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (57254539/312500000) := sin_encl2 _ (3035/1024) (iadd (851821817/5000000000) (57254539/312500000) (imul_nn (1767875617/10000000000) (353582653/2000000000) pt89.2 hd15.1 (by norm_num)) (imul_nx (-64231983/10000000000) (64231983/10000000000) pt89.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2544298713/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1255787331/5000000000) := imul_px (-2544298713/10000000000) (-1255787331/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (54406251/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (236529069/5000000000) := imul_nn (54406251/1250000000) (236529069/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-7442856829/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-275588517/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (18849363953/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (478121987/125000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (198453/65536) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (199307/65536) := imul_nn (198453/65536) (199307/65536) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6215/2048) (427/65536) (by norm_num) hx16
  have hc16 : (-1989968683/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9935725539/10000000000) := cos_encl2 _ (6215/2048) (isub (-1989968683/2000000000) (-9935725539/10000000000) (imul_py (-9942890001/10000000000) (-9942678953/10000000000) pt90.1 hd16.1 (by norm_num)) (imul_px (-3476707/5000000000) (3476707/5000000000) pt90.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (200481/2000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (141499189/1250000000) := sin_encl2 _ (6215/2048) (iadd (200481/2000000) (141499189/1250000000) (imul_nn (1067187929/10000000000) (1067210583/10000000000) pt90.2 hd16.1 (by norm_num)) (imul_nx (-64782929/10000000000) (64782929/10000000000) pt90.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-62186551/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-614293329/2500000000) := imul_px (-62186551/250000000) (-614293329/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (30987707/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (282998513/10000000000) := imul_nn (30987707/1250000000) (282998513/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-9930318869/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-9346886241/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18973314781/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (38532757473/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3244713/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3258711/1048576) := imul_nn (3244713/1048576) (3258711/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6351/2048) (6999/1048576) (by norm_num) hx17
  have hc17 : (-9994496177/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4994433027/5000000000) := cos_encl2 _ (6351/2048) (isub (-9994496177/10000000000) (-4994433027/5000000000) (imul_py (-4995896203/5000000000) (-399662793/400000000) pt91.1 hd17.1 (by norm_num)) (imul_px (-2703771/10000000000) (2703771/10000000000) pt91.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (338371583/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (117941593/2500000000) := sin_encl2 _ (6351/2048) (iadd (338371583/10000000000) (117941593/2500000000) (imul_nn (81012893/2000000000) (40507349/1000000000) pt91.2 hd17.1 (by norm_num)) (imul_nx (-33346441/5000000000) (33346441/5000000000) pt91.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1212011413/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2395990123/10000000000) := imul_px (-1212011413/5000000000) (-2395990123/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (10145483/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (114420221/10000000000) := imul_nn (10145483/1250000000) (114420221/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-2470868339/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2935719091/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (19013896713/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (19323588847/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp93 rp94 h1 h2
  have hx18 : (3310115/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3324381/1048576) := imul_nn (3310115/1048576) (3324381/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6479/2048) (7133/1048576) (by norm_num) hx18
  have hc18 : (-9999079341/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9995857643/10000000000) := cos_encl2 _ (6479/2048) (isub (-9999079341/10000000000) (-9995857643/10000000000) (imul_py (-1249698019/1250000000) (-78104319/78125000) pt92.1 hd18.1 (by norm_num)) (imul_nx (-1495189/10000000000) (1495189/10000000000) pt92.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-143903553/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-151783707/10000000000) := sin_encl2 _ (6479/2048) (iadd (-143903553/5000000000) (-151783707/10000000000) (imul_py (-4395959/200000000) (-219792863/10000000000) pt92.2 hd18.1 (by norm_num)) (imul_nx (-17002289/2500000000) (17002289/2500000000) pt92.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2356806953/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-465918699/2000000000) := imul_px (-2356806953/10000000000) (-465918699/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-2713473/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-17687043/5000000000) := imul_px (-2713473/400000000) (-17687043/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1838893581/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-14072469859/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (37959956601/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4826475451/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (872658043/1250000000) (1838893581/2500000000) hM hS18 (by norm_num)
  have e2 := imul_nn (414593901/100000000) (42352322083/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-21211262577/5000000000) (-4193268291/1000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (601812929/1000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (7775213497/10000000000) := iadd (601812929/1000000000) (7775213497/10000000000) (iadd (12110163611/2500000000) (49707896407/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8068145587/5000000000) (-7684887837/5000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-4826475451/2500000000) (-941584861/500000000) hM hI18 (by norm_num)
  have f3 := icmul (-24421257/200000000) (-159183387/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (1666069797/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (257859449/500000000) := isub (1666069797/5000000000) (257859449/500000000) (isub (1347703023/5000000000) (393612613/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (601812929/1000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1666069797/5000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (1/2) (129/256) (351/320) (1977215/8388608) (601812929/1000000000) (1666069797/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (699/640) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (699/640) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (198455/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199369/262144) := imul_nn (198455/262144) (199369/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (777/1024) (457/262144) (by norm_num) hx2
  have hc2 : (7244691399/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1817172993/2500000000) := cos_encl2 _ (777/1024) (isub (7244691399/10000000000) (1817172993/2500000000) (imul_nn (7256686171/10000000000) (18141743/25000000) pt76.1 hd2.1 (by norm_num)) (imul_px (-2998693/2500000000) (2998693/2500000000) pt76.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6867770913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3446541407/5000000000) := sin_encl2 _ (777/1024) (iadd (6867770913/10000000000) (3446541407/5000000000) (imul_nn (1376084327/2000000000) (1720108023/2500000000) pt76.2 hd2.1 (by norm_num)) (imul_px (-6325361/5000000000) (6325361/5000000000) pt76.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1273775841/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5125844873/10000000000) := imul_nn (1273775841/2500000000) (5125844873/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (483001977/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (607620899/1250000000) := imul_nn (483001977/1000000000) (607620899/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3773775841/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15125844873/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (483001977/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (607620899/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3 : (19659/16384) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (19749/16384) := imul_nn (19659/16384) (19749/16384) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2463/2048) (45/16384) (by norm_num) hx3
  have hc3 : (3573350781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3624615099/10000000000) := cos_encl2 _ (2463/2048) (isub (3573350781/10000000000) (3624615099/10000000000) (imul_nn (449872019/1250000000) (112468429/312500000) pt77.1 hd3.1 (by norm_num)) (imul_px (-25625371/10000000000) (25625371/10000000000) pt77.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9319992691/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4669898863/5000000000) := sin_encl2 _ (2463/2048) (iadd (9319992691/10000000000) (4669898863/5000000000) (imul_nn (2332469403/2500000000) (1865982561/2000000000) pt77.2 hd3.1 (by norm_num)) (imul_px (-9884921/10000000000) (9884921/10000000000) pt77.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2045443187/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2083711613/10000000000) := imul_nn (2045443187/10000000000) (2083711613/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2667456503/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5369244583/10000000000) := imul_nn (2667456503/5000000000) (5369244583/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17140546551/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8604778243/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1270616597/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (409208471/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4 : (1587641/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1594951/1048576) := imul_nn (1587641/1048576) (1594951/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (777/512) (3655/1048576) (by norm_num) hx4
  have hc4 : (497120167/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (70842287/1250000000) := cos_encl2 _ (777/512) (isub (497120167/10000000000) (70842287/1250000000) (imul_nn (106385523/2000000000) (16622839/312500000) pt78.1 hd4.1 (by norm_num)) (imul_px (-4350931/1250000000) (4350931/1250000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983927651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993848299/5000000000) := sin_encl2 _ (777/512) (iadd (9983927651/10000000000) (4993848299/5000000000) (imul_nn (312055681/312500000) (9985842457/10000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-1854141/10000000000) (1854141/10000000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (245882537/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (28183887/1000000000) := imul_nn (245882537/10000000000) (28183887/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4938189251/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (248344001/500000000) := imul_nn (4938189251/10000000000) (248344001/500000000) hp4 hs4 (by norm_num)
  have hS4 : (543325909/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4372848839/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15103122027/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3039418359/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5 : (1843195/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1851397/1048576) := imul_nn (1843195/1048576) (1851397/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (451/256) (4101/1048576) (by norm_num) hx5
  have hc5 : (-1936045917/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232404041/1250000000) := cos_encl2 _ (451/256) (isub (-1936045917/10000000000) (-232404041/1250000000) (imul_py (-94882319/500000000) (-379526373/2000000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-38399537/10000000000) (38399537/10000000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4905399637/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4912858913/5000000000) := sin_encl2 _ (451/256) (iadd (4905399637/5000000000) (4912858913/5000000000) (imul_nn (2454555251/2500000000) (306821753/312500000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-742173/1000000000) (742173/1000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-860400063/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-102635559/1250000000) := imul_px (-860400063/10000000000) (-102635559/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2166349741/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2183328443/5000000000) := imul_nn (2166349741/5000000000) (2183328443/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (661041161/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4167577721/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19435821509/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19563748681/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6 : (2051579/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2060805/1048576) := imul_nn (2051579/1048576) (2060805/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (251/128) (4613/1048576) (by norm_num) hx6
  have hc6 : (-1921938499/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3762465873/10000000000) := cos_encl2 _ (251/128) (isub (-1921938499/5000000000) (-3762465873/10000000000) (imul_py (-1901594919/5000000000) (-3803153033/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-1017179/250000000) (1017179/250000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (576983307/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1853057031/2000000000) := sin_encl2 _ (251/128) (iadd (576983307/625000000) (1853057031/2000000000) (imul_nn (2312116071/2500000000) (9248553783/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-4182843/2500000000) (4182843/2500000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-48697243/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1514668031/10000000000) := imul_px (-48697243/312500000) (-1514668031/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3716448517/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3756156341/10000000000) := imul_nn (3716448517/10000000000) (3756156341/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14967717249/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15155642853/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11576135013/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11659952511/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7 : (2228537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2238151/1048576) := imul_nn (2228537/1048576) (2238151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2181/1024) (4807/1048576) (by norm_num) hx7
  have hc7 : (-5342983019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-263260059/500000000) := cos_encl2 _ (2181/1024) (isub (-5342983019/10000000000) (-263260059/500000000) (imul_py (-165753749/312500000) (-5304064231/10000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-38863051/10000000000) (38863051/10000000000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8452995211/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8501715781/10000000000) := sin_encl2 _ (2181/1024) (iadd (8452995211/10000000000) (8501715781/10000000000) (imul_nn (1695462191/2000000000) (8477400037/10000000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-759867/312500000) (759867/312500000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-400833279/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-392006677/2000000000) := imul_px (-400833279/2000000000) (-392006677/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (15733637/50000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1594507507/5000000000) := imul_nn (15733637/50000000) (1594507507/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6481775427/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3298902367/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13149498713/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6627230009/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8 : (595295/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (597921/262144) := imul_nn (595295/262144) (597921/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4661/2048) (1313/262144) (by norm_num) hx8
  have hc8 : (-6519111347/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6442741773/10000000000) := cos_encl2 _ (4661/2048) (isub (-6519111347/10000000000) (-6442741773/10000000000) (imul_py (-810120901/1250000000) (-810110739/1250000000) pt82.1 hd8.1 (by norm_num)) (imul_px (-38144139/10000000000) (38144139/10000000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (14810593/19531250) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3824020777/5000000000) := sin_encl2 _ (4661/2048) (iadd (14810593/19531250) (3824020777/5000000000) (imul_nn (7615484821/10000000000) (7615580349/10000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-6492241/2000000000) (6492241/2000000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1143104483/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1120572951/5000000000) := imul_px (-1143104483/5000000000) (-1120572951/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1318899849/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (670529319/2500000000) := imul_nn (1318899849/5000000000) (670529319/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (166833467/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5477231783/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7234199281/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (228054979/78125000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9 : (2516047/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2527153/1048576) := imul_nn (2516047/1048576) (2527153/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4925/2048) (5553/1048576) (by norm_num) hx9
  have hc9 : (-1860439543/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7370487129/10000000000) := cos_encl2 _ (4925/2048) (isub (-1860439543/2500000000) (-7370487129/10000000000) (imul_py (-3703087289/5000000000) (-7406070723/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_px (-17791797/5000000000) (17791797/5000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (667995367/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3379245221/5000000000) := sin_encl2 _ (4925/2048) (iadd (667995367/1000000000) (3379245221/5000000000) (imul_nn (1343834989/2000000000) (6719269167/10000000000) pt83.2 hd9.1 (by norm_num)) (imul_nx (-1568851/400000000) (1568851/400000000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1229693787/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-241501443/1000000000) := imul_px (-1229693787/5000000000) (-241501443/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (2188754179/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (223357801/1000000000) := imul_nn (2188754179/10000000000) (223357801/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (4108977157/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (533715571/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31125551303/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15712307661/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10 : (1318265/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1324167/524288) := imul_nn (1318265/524288) (1324167/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5161/2048) (2951/524288) (by norm_num) hx10
  have hc10 : (-8162410193/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-202418231/250000000) := cos_encl2 _ (5161/2048) (isub (-8162410193/10000000000) (-202418231/250000000) (imul_py (-4064817053/5000000000) (-8129505327/10000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-32776087/10000000000) (32776087/10000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (722162141/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5868906059/10000000000) := sin_encl2 _ (5161/2048) (iadd (722162141/1250000000) (5868906059/10000000000) (imul_nn (363940967/625000000) (1164629543/2000000000) pt84.2 hd10.1 (by norm_num)) (imul_nx (-5719793/1250000000) (5719793/1250000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2558069923/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2514761919/10000000000) := imul_px (-2558069923/10000000000) (-2514761919/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (224296231/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (919646999/5000000000) := imul_nn (224296231/1250000000) (919646999/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (5659884391/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6024687217/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32919921151/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (831597733/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11 : (686511/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (689489/262144) := imul_nn (686511/262144) (689489/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5375/2048) (1489/262144) (by norm_num) hx11
  have hc11 : (-8720738261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2166109907/2500000000) := cos_encl2 _ (5375/2048) (isub (-8720738261/10000000000) (-2166109907/2500000000) (imul_py (-8692659059/10000000000) (-869251883/1000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-14039601/5000000000) (14039601/5000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2446996627/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2496411537/5000000000) := sin_encl2 _ (5375/2048) (iadd (2446996627/5000000000) (2496411537/5000000000) (imul_nn (494336829/1000000000) (2471724019/5000000000) pt85.2 hd11.1 (by norm_num)) (imul_nx (-12343759/2500000000) (12343759/2500000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2604888979/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-160246301/625000000) := imul_px (-2604888979/10000000000) (-160246301/625000000) hp11 hc11 (by norm_num)
  have hi11 : (1448207801/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (745679403/5000000000) := imul_nn (1448207801/10000000000) (745679403/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (763748853/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3460746401/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4296016119/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17377634063/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12 : (2845647/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2858033/1048576) := imul_nn (2845647/1048576) (2858033/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2785/1024) (6193/1048576) (by norm_num) hx12
  have hc12 : (-4573723841/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9098921853/10000000000) := cos_encl2 _ (2785/1024) (isub (-4573723841/5000000000) (-9098921853/10000000000) (imul_py (-1140408041/1250000000) (-9123105207/10000000000) pt86.1 hd12.1 (by norm_num)) (imul_px (-12091677/5000000000) (12091677/5000000000) pt86.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4040682119/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4148519451/10000000000) := sin_encl2 _ (2785/1024) (iadd (4040682119/10000000000) (4148519451/10000000000) (imul_nn (4094565077/10000000000) (4094636493/10000000000) pt86.2 hd12.1 (by norm_num)) (imul_nx (-26941479/5000000000) (26941479/5000000000) pt86.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1307567111/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2576131013/10000000000) := imul_px (-1307567111/5000000000) (-2576131013/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (45760703/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (296501701/2500000000) := imul_nn (45760703/400000000) (296501701/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (43986119/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (221153847/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35512146527/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3594127493/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13 : (1468743/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1475257/524288) := imul_nn (1468743/524288) (1475257/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2875/1024) (3257/524288) (by norm_num) hx13
  have hc13 : (-2366957571/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9426920399/10000000000) := cos_encl2 _ (2875/1024) (isub (-2366957571/2500000000) (-9426920399/10000000000) (imul_py (-9447466491/10000000000) (-295227631/312500000) pt87.1 hd13.1 (by norm_num)) (imul_px (-20363793/10000000000) (20363793/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (40240763/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (66734081/200000000) := sin_encl2 _ (2875/1024) (iadd (40240763/125000000) (66734081/200000000) (imul_nn (1638975459/5000000000) (819503543/2500000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-29344939/5000000000) (29344939/5000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1299863259/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2562685177/10000000000) := imul_px (-1299863259/5000000000) (-2562685177/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (875148213/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (458104853/5000000000) := imul_nn (875148213/10000000000) (458104853/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-134991583/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1678069789/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1819364737/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9214371159/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14 : (1511179/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1517813/524288) := imul_nn (1511179/524288) (1517813/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1479/512) (3317/524288) (by norm_num) hx14
  have hc14 : (-48488441/50000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4832915793/5000000000) := cos_encl2 _ (1479/512) (isub (-48488441/50000000) (-4832915793/5000000000) (imul_py (-9681856777/10000000000) (-9681663009/10000000000) pt88.1 hd14.1 (by norm_num)) (imul_px (-15831423/10000000000) (15831423/10000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1220512369/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (80111961/312500000) := sin_encl2 _ (1479/512) (iadd (1220512369/5000000000) (80111961/312500000) (imul_nn (156392419/625000000) (1251164393/5000000000) pt88.2 hd14.1 (by norm_num)) (imul_nx (-30626983/5000000000) (30626983/5000000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2565236427/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-506116867/2000000000) := imul_px (-2565236427/10000000000) (-506116867/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (639077859/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (678119953/10000000000) := imul_nn (639077859/10000000000) (678119953/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-945020351/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1052163531/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37026372599/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37535604589/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp74 rp75 h1 h2
  have hx15 : (3100997/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3114683/1048576) := imul_nn (3100997/1048576) (3114683/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3035/1024) (6843/1048576) (by norm_num) hx15
  have hc15 : (-1970804191/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9830736583/10000000000) := cos_encl2 _ (3035/1024) (isub (-1970804191/2000000000) (-9830736583/10000000000) (imul_py (-2460620891/2500000000) (-4921136987/5000000000) pt89.1 hd15.1 (by norm_num)) (imul_px (-11537391/10000000000) (11537391/10000000000) pt89.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (851821817/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (57254539/312500000) := sin_encl2 _ (3035/1024) (iadd (851821817/5000000000) (57254539/312500000) (imul_nn (1767875617/10000000000) (353582653/2000000000) pt89.2 hd15.1 (by norm_num)) (imul_nx (-64231983/10000000000) (64231983/10000000000) pt89.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1258763167/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1242573109/5000000000) := imul_px (-1258763167/5000000000) (-1242573109/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (430670021/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1828439/39062500) := imul_nn (430670021/10000000000) (1828439/39062500) hp15 hs15 (by norm_num)
  have hS15 : (-7242628089/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3346900171/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1872852131/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38003684973/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16 : (198453/65536) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (199307/65536) := imul_nn (198453/65536) (199307/65536) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6215/2048) (427/65536) (by norm_num) hx16
  have hc16 : (-1989968683/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9935725539/10000000000) := cos_encl2 _ (6215/2048) (isub (-1989968683/2000000000) (-9935725539/10000000000) (imul_py (-9942890001/10000000000) (-9942678953/10000000000) pt90.1 hd16.1 (by norm_num)) (imul_px (-3476707/5000000000) (3476707/5000000000) pt90.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (200481/2000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (141499189/1250000000) := sin_encl2 _ (6215/2048) (iadd (200481/2000000) (141499189/1250000000) (imul_nn (1067187929/10000000000) (1067210583/10000000000) pt90.2 hd16.1 (by norm_num)) (imul_nx (-64782929/10000000000) (64782929/10000000000) pt90.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-246066773/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2430704249/10000000000) := imul_px (-246066773/1000000000) (-2430704249/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (245231219/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2239601/80000000) := imul_nn (245231219/10000000000) (2239601/80000000) hp16 hs16 (by norm_num)
  have hS16 : (-9703295819/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-9124504591/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (37702273839/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (19141817549/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (4490967103/10000000000) (4813744411/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (2573622013/625000000) (41992362249/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-246066773/62500000) (-2430704249/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (6298235631/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (1978709669/2500000000) := iadd (6298235631/10000000000) (1978709669/2500000000) (iadd (45668919311/10000000000) (2340305333/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5321651301/5000000000) (-9965669857/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-189922721/100000000) (-3711317581/2000000000) hM hI16 (by norm_num)
  have f3 := icmul (245231219/625000000) (2239601/5000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3434083303/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5102902739/10000000000) := isub (3434083303/10000000000) (5102902739/10000000000) (isub (7913285303/10000000000) (9026602243/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6298235631/10000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3434083303/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (129/256) (65/128) (351/320) (2074563/8388608) (6298235631/10000000000) (3434083303/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (87/80) ≤ t) (h4 : t ≤ (699/640)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (699/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2 : (790307/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (793821/1048576) := imul_nn (790307/1048576) (793821/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1547/2048) (1757/1048576) (by norm_num) hx2
  have hc2 : (7268674381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7291659133/10000000000) := cos_encl2 _ (1547/2048) (isub (7268674381/10000000000) (7291659133/10000000000) (imul_nn (3640080823/5000000000) (1820042967/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2297453/2000000000) (2297453/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (342169023/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1716946871/2500000000) := sin_encl2 _ (1547/2048) (iadd (342169023/500000000) (1716946871/2500000000) (imul_nn (6855579159/10000000000) (1371117757/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12198699/10000000000) (12198699/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5098147999/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2564068687/5000000000) := imul_nn (5098147999/10000000000) (2564068687/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4799852707/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (75469273/156250000) := imul_nn (4799852707/10000000000) (75469273/156250000) hp2 hs2 (by norm_num)
  have hS2 : (15098147999/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7564068687/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4799852707/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (75469273/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3 : (1252671/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1258177/1048576) := imul_nn (1252671/1048576) (1258177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (613/512) (2753/1048576) (by norm_num) hx3
  have hc3 : (1812296287/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (367349367/1000000000) := cos_encl2 _ (613/512) (isub (1812296287/5000000000) (367349367/1000000000) (imul_nn (3649036833/10000000000) (3649049411/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24444259/10000000000) (24444259/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4650417633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4660014131/5000000000) := sin_encl2 _ (613/512) (iadd (4650417633/5000000000) (4660014131/5000000000) (imul_nn (9310415719/10000000000) (9310447809/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9580453/10000000000) (9580453/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (103294503/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (525691919/2500000000) := imul_nn (103294503/500000000) (525691919/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (13252871/25000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2667468073/5000000000) := imul_nn (13252871/25000000) (2667468073/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17164038059/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (344618101/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10101001107/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5082484809/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4 : (790307/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (793821/524288) := imul_nn (790307/524288) (793821/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1547/1024) (1757/524288) (by norm_num) hx4
  have hc4 : (17710169/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (316816093/5000000000) := cos_encl2 _ (1547/1024) (isub (17710169/312500000) (316816093/5000000000) (imul_nn (600177111/10000000000) (600180483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33451703/10000000000) (33451703/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (19492003/19531250) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9983984253/10000000000) := sin_encl2 _ (1547/1024) (iadd (19492003/19531250) (9983984253/10000000000) (imul_nn (2495479217/2500000000) (9981972921/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-502833/2500000000) (502833/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (55759279/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (313403467/10000000000) := imul_nn (55759279/2000000000) (313403467/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4909541117/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (77159691/156250000) := imul_nn (4909541117/10000000000) (77159691/156250000) hp4 hs4 (by norm_num)
  have hS4 : (8721417227/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17544308517/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (938158889/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7551594921/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5 : (458753/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (460799/262144) := imul_nn (458753/262144) (460799/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (449/256) (1023/262144) (by norm_num) hx5
  have hc5 : (-929627881/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1782497993/10000000000) := cos_encl2 _ (449/256) (isub (-929627881/5000000000) (-1782497993/10000000000) (imul_py (-1820883811/10000000000) (-227608743/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38371951/10000000000) (38371951/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4912820461/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (245998189/250000000) := sin_encl2 _ (449/256) (iadd (4912820461/5000000000) (245998189/250000000) (imul_nn (2458186701/2500000000) (4916410839/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3552941/5000000000) (3552941/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-51318461/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-24445723/312500000) := imul_px (-51318461/625000000) (-24445723/312500000) hp5 hc5 (by norm_num)
  have hi5 : (4312059097/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4345566211/10000000000) := imul_nn (4312059097/10000000000) (4345566211/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8310869539/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16762045381/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19322601321/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19448756053/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6 : (1021489/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025999/524288) := imul_nn (1021489/524288) (1025999/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3999/2048) (2255/524288) (by norm_num) hx6
  have hc6 : (-941550643/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1843170953/5000000000) := cos_encl2 _ (3999/2048) (isub (-941550643/2500000000) (-1843170953/5000000000) (imul_py (-3726289473/10000000000) (-745251001/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39913099/10000000000) (39913099/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (926369137/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (116197891/125000000) := sin_encl2 _ (3999/2048) (iadd (926369137/1000000000) (116197891/125000000) (imul_nn (9279718407/10000000000) (9279804243/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-16027037/10000000000) (16027037/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1516173449/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-11513063/78125000) := imul_px (-1516173449/10000000000) (-11513063/78125000) hp6 hc6 (by norm_num)
  have hi6 : (3703303581/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (149690223/400000000) := imul_nn (3703303581/10000000000) (149690223/400000000) hp6 hs6 (by norm_num)
  have hS6 : (15105565629/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15288373317/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11512952451/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5797752907/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp107 rp108 h1 h2
  have hx7 : (1109347/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1114269/524288) := imul_nn (1109347/524288) (1114269/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4343/2048) (2461/524288) (by norm_num) hx7
  have hc7 : (-5265267139/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-259258273/500000000) := cos_encl2 _ (4343/2048) (isub (-5265267139/10000000000) (-259258273/500000000) (imul_py (-5225245083/10000000000) (-1306296879/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5002757/1250000000) (5002757/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8501621501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4275384939/5000000000) := sin_encl2 _ (4343/2048) (iadd (8501621501/10000000000) (4275384939/5000000000) (imul_nn (8526148723/10000000000) (266445083/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-12263611/5000000000) (12263611/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1960059509/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1915622461/10000000000) := imul_px (-1960059509/10000000000) (-1915622461/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3140863533/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (127325109/400000000) := imul_nn (3140863533/10000000000) (127325109/400000000) hp7 hs7 (by norm_num)
  have hS7 : (328637653/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1671593857/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5233353687/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26374139353/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8 : (2370921/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2381463/1048576) := imul_nn (2370921/1048576) (2381463/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4641/2048) (5271/1048576) (by norm_num) hx8
  have hc8 : (-6444886907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3183804531/5000000000) := cos_encl2 _ (4641/2048) (isub (-6444886907/10000000000) (-3183804531/5000000000) (imul_py (-1281257691/2000000000) (-3203103757/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-9649613/2500000000) (9649613/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1529241329/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (60239923/78125000) := sin_encl2 _ (4641/2048) (iadd (1529241329/2000000000) (60239923/78125000) (imul_nn (7678409887/10000000000) (3839253451/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16101621/5000000000) (16101621/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2241894021/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-439418273/2000000000) := imul_px (-2241894021/10000000000) (-439418273/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2638260991/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (167638657/625000000) := imul_nn (2638260991/10000000000) (167638657/625000000) hp8 hs8 (by norm_num)
  have hS8 : (10903612099/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11175659491/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14402514713/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5811271573/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp111 rp112 h1 h2
  have hx9 : (2505343/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2516353/1048576) := imul_nn (2505343/1048576) (2516353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (613/256) (5505/1048576) (by norm_num) hx9
  have hc9 : (-1843140131/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3650556863/5000000000) := cos_encl2 _ (613/256) (isub (-1843140131/2500000000) (-3650556863/5000000000) (imul_py (-7336887681/10000000000) (-7336786569/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-35672843/10000000000) (35672843/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6756244683/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6833375311/10000000000) := sin_encl2 _ (613/256) (iadd (6756244683/10000000000) (6833375311/10000000000) (imul_nn (849345397/1250000000) (3397428409/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-38518493/10000000000) (38518493/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2415695997/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-474367753/2000000000) := imul_px (-2415695997/10000000000) (-474367753/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (438966537/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (559756591/2500000000) := imul_nn (438966537/2000000000) (559756591/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (4243958051/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4401910363/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30999862111/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31295384229/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10 : (2625319/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2637017/1048576) := imul_nn (2625319/1048576) (2637017/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5139/2048) (5849/1048576) (by norm_num) hx10
  have hc10 : (-2024894979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-803352041/1000000000) := cos_encl2 _ (5139/2048) (isub (-2024894979/2500000000) (-803352041/1000000000) (imul_py (-8066612911/10000000000) (-1613297483/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6593401/2000000000) (6593401/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5865052267/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1488784003/2500000000) := sin_encl2 _ (5139/2048) (iadd (5865052267/10000000000) (1488784003/2500000000) (imul_nn (2955024083/5000000000) (5910140113/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-44995899/10000000000) (44995899/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-100625989/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2472788409/10000000000) := imul_px (-100625989/400000000) (-2472788409/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (451328699/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (115600411/625000000) := imul_nn (451328699/2500000000) (115600411/625000000) hp10 hs10 (by norm_num)
  have hS10 : (5972266377/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6331032317/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32805176907/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6628998161/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11 : (1367139/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1373085/524288) := imul_nn (1367139/524288) (1373085/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (669/256) (2973/524288) (by norm_num) hx11
  have hc11 : (-8665178671/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-860787211/1000000000) := cos_encl2 _ (669/256) (isub (-8665178671/10000000000) (-860787211/1000000000) (imul_py (-8636594819/10000000000) (-4318227981/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7145963/2500000000) (7145963/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (311981351/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1017946221/2000000000) := sin_encl2 _ (669/256) (iadd (311981351/625000000) (1017946221/2000000000) (imul_nn (2520337919/5000000000) (5040756883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24487111/5000000000) (24487111/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1282081047/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2523454213/10000000000) := imul_px (-1282081047/5000000000) (-2523454213/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (292670019/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (376532789/2500000000) := imul_nn (292670019/2000000000) (376532789/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (3408104283/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (475947263/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17134263501/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34651121961/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp117 rp118 h1 h2
  have hx12 : (2833285/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2845819/1048576) := imul_nn (2833285/1048576) (2845819/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2773/1024) (6267/1048576) (by norm_num) hx12
  have hc12 : (-9099764579/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9049383279/10000000000) := cos_encl2 _ (2773/1024) (isub (-9099764579/10000000000) (-9049383279/10000000000) (imul_py (-1134331871/1250000000) (-907449289/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-25109611/10000000000) (25109611/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4146954827/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4255502429/10000000000) := sin_encl2 _ (2773/1024) (iadd (4146954827/10000000000) (4255502429/10000000000) (imul_nn (4201191109/10000000000) (4201266147/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27118141/5000000000) (27118141/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1288186161/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2537356257/10000000000) := imul_px (-1288186161/5000000000) (-2537356257/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1162764517/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (150604977/1250000000) := imul_nn (1162764517/10000000000) (150604977/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (831731961/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1270221847/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35431291519/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35855961777/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13 : (2924879/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2937521/1048576) := imul_nn (2924879/1048576) (2937521/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5725/2048) (6321/1048576) (by norm_num) hx13
  have hc13 : (-9427202939/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4693061853/5000000000) := cos_encl2 _ (5725/2048) (isub (-9427202939/10000000000) (-4693061853/5000000000) (imul_py (-9406748781/10000000000) (-1175822233/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-10227079/5000000000) (10227079/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1668162707/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (344979813/1000000000) := sin_encl2 _ (5725/2048) (iadd (1668162707/5000000000) (344979813/1000000000) (imul_nn (1696515473/5000000000) (1696546299/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-14176383/2500000000) (14176383/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-640691199/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1263078383/5000000000) := imul_px (-640691199/2500000000) (-1263078383/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (897929889/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (187564037/2000000000) := imul_nn (897929889/10000000000) (187564037/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-346206567/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1255934919/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1135288169/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18396890981/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp121 rp122 h1 h2
  have hx14 : (3009001/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3022359/1048576) := imul_nn (3009001/1048576) (3022359/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2945/1024) (6679/1048576) (by norm_num) hx14
  have hc14 : (-2416507499/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4816196707/5000000000) := cos_encl2 _ (2945/1024) (isub (-2416507499/2500000000) (-4816196707/5000000000) (imul_py (-4824654789/5000000000) (-1206139229/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-8360209/5000000000) (8360209/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1281761313/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2686500187/10000000000) := sin_encl2 _ (2945/1024) (iadd (1281761313/5000000000) (2686500187/10000000000) (imul_nn (131249239/500000000) (2625038033/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-30731077/5000000000) (30731077/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2530639161/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2495966329/10000000000) := imul_px (-2530639161/10000000000) (-2495966329/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (664265451/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (351672951/5000000000) := imul_nn (664265451/10000000000) (351672951/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1065417999/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-58623457/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36993486859/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4687140983/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (1831983031/10000000000) (1048770843/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (40230416959/10000000000) (40953894339/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-17714474127/5000000000) (-17471764303/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (829181467/1250000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8107907419/10000000000) := iadd (829181467/1250000000) (8107907419/10000000000) (iadd (4206239999/1000000000) (1722057441/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1163636221/2500000000) (-4080192607/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-18455617621/10000000000) (-3612645201/2000000000) hM hI14 (by norm_num)
  have f3 := icmul (4649858157/5000000000) (2461710657/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3561838493/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (50757087/100000000) := isub (3561838493/10000000000) (50757087/100000000) (isub (13408681121/10000000000) (7187712507/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (829181467/1250000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3561838493/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (65/128) (131/256) (699/640) (4392401/16777216) (829181467/1250000000) (3561838493/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (87/80) ≤ t) (h4 : t ≤ (699/640)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (699/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp123 rp124 h1 h2
  have hx2 : (790307/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (793821/1048576) := imul_nn (790307/1048576) (793821/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1547/2048) (1757/1048576) (by norm_num) hx2
  have hc2 : (7268674381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7291659133/10000000000) := cos_encl2 _ (1547/2048) (isub (7268674381/10000000000) (7291659133/10000000000) (imul_nn (3640080823/5000000000) (1820042967/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2297453/2000000000) (2297453/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (342169023/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1716946871/2500000000) := sin_encl2 _ (1547/2048) (iadd (342169023/500000000) (1716946871/2500000000) (imul_nn (6855579159/10000000000) (1371117757/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12198699/10000000000) (12198699/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2542181477/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2557135681/5000000000) := imul_nn (2542181477/5000000000) (2557135681/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4786874231/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (75265211/156250000) := imul_nn (4786874231/10000000000) (75265211/156250000) hp2 hs2 (by norm_num)
  have hS2 : (7542181477/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7557135681/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4786874231/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (75265211/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp125 rp126 h1 h2
  have hx3 : (1252671/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1258177/1048576) := imul_nn (1252671/1048576) (1258177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (613/512) (2753/1048576) (by norm_num) hx3
  have hc3 : (1812296287/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (367349367/1000000000) := cos_encl2 _ (613/512) (isub (1812296287/5000000000) (367349367/1000000000) (imul_nn (3649036833/10000000000) (3649049411/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24444259/10000000000) (24444259/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4650417633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4660014131/5000000000) := sin_encl2 _ (613/512) (iadd (4650417633/5000000000) (4660014131/5000000000) (imul_nn (9310415719/10000000000) (9310447809/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9580453/10000000000) (9580453/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2057043333/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2093763057/10000000000) := imul_nn (2057043333/10000000000) (2093763057/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5278447381/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (531209051/1000000000) := imul_nn (5278447381/10000000000) (531209051/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (17141406287/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17208034419/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2516330403/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5064532007/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4 : (790307/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (793821/524288) := imul_nn (790307/524288) (793821/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1547/1024) (1757/524288) (by norm_num) hx4
  have hc4 : (17710169/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (316816093/5000000000) := cos_encl2 _ (1547/1024) (isub (17710169/312500000) (316816093/5000000000) (imul_nn (600177111/10000000000) (600180483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33451703/10000000000) (33451703/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (19492003/19531250) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9983984253/10000000000) := sin_encl2 _ (1547/1024) (iadd (19492003/19531250) (9983984253/10000000000) (imul_nn (2495479217/2500000000) (9981972921/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-502833/2500000000) (502833/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (277290743/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (155855441/5000000000) := imul_nn (277290743/10000000000) (155855441/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (195321077/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1227887647/2500000000) := imul_nn (195321077/400000000) (1227887647/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1741869703/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17519745301/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14948348537/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7520307301/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp129 rp130 h1 h2
  have hx5 : (458753/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (460799/262144) := imul_nn (458753/262144) (460799/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (449/256) (1023/262144) (by norm_num) hx5
  have hc5 : (-929627881/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1782497993/10000000000) := cos_encl2 _ (449/256) (isub (-929627881/5000000000) (-1782497993/10000000000) (imul_py (-1820883811/10000000000) (-227608743/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38371951/10000000000) (38371951/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4912820461/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (245998189/250000000) := sin_encl2 _ (449/256) (iadd (4912820461/5000000000) (245998189/250000000) (imul_nn (2458186701/2500000000) (4916410839/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3552941/5000000000) (3552941/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-203987359/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-9717007/125000000) := imul_px (-203987359/2500000000) (-9717007/125000000) hp5 hc5 (by norm_num)
  have hi5 : (4285034687/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4318331833/10000000000) := imul_nn (4285034687/10000000000) (4318331833/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8301373797/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16742384741/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2404172903/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3871789287/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp131 rp132 h1 h2
  have hx6 : (1021489/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025999/524288) := imul_nn (1021489/524288) (1025999/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3999/2048) (2255/524288) (by norm_num) hx6
  have hc6 : (-941550643/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1843170953/5000000000) := cos_encl2 _ (3999/2048) (isub (-941550643/2500000000) (-1843170953/5000000000) (imul_py (-3726289473/10000000000) (-745251001/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39913099/10000000000) (39913099/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (926369137/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (116197891/125000000) := sin_encl2 _ (3999/2048) (iadd (926369137/1000000000) (116197891/125000000) (imul_nn (9279718407/10000000000) (9279804243/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-16027037/10000000000) (16027037/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1505598721/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-22865529/156250000) := imul_px (-1505598721/10000000000) (-22865529/156250000) hp6 hc6 (by norm_num)
  have hi6 : (1838737343/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3716154777/10000000000) := imul_nn (1838737343/5000000000) (3716154777/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15097148873/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3055798177/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2291085791/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5768775303/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp133 rp134 h1 h2
  have hx7 : (1109347/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1114269/524288) := imul_nn (1109347/524288) (1114269/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4343/2048) (2461/524288) (by norm_num) hx7
  have hc7 : (-5265267139/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-259258273/500000000) := cos_encl2 _ (4343/2048) (isub (-5265267139/10000000000) (-259258273/500000000) (imul_py (-5225245083/10000000000) (-1306296879/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5002757/1250000000) (5002757/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8501621501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4275384939/5000000000) := sin_encl2 _ (4343/2048) (iadd (8501621501/10000000000) (4275384939/5000000000) (imul_nn (8526148723/10000000000) (266445083/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-12263611/5000000000) (12263611/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-972608513/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1901116733/10000000000) := imul_px (-972608513/5000000000) (-1901116733/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3117079873/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (7897559/25000000) := imul_nn (3117079873/10000000000) (7897559/25000000) hp7 hs7 (by norm_num)
  have hS7 : (13151931847/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1672234269/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26027937783/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6558531203/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp135 rp136 h1 h2
  have hx8 : (2370921/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2381463/1048576) := imul_nn (2370921/1048576) (2381463/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4641/2048) (5271/1048576) (by norm_num) hx8
  have hc8 : (-6444886907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3183804531/5000000000) := cos_encl2 _ (4641/2048) (isub (-6444886907/10000000000) (-3183804531/5000000000) (imul_py (-1281257691/2000000000) (-3203103757/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-9649613/2500000000) (9649613/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1529241329/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (60239923/78125000) := sin_encl2 _ (4641/2048) (iadd (1529241329/2000000000) (60239923/78125000) (imul_nn (7678409887/10000000000) (3839253451/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16101621/5000000000) (16101621/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1111878687/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-217931717/1000000000) := imul_px (-1111878687/5000000000) (-217931717/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (261691779/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1330259847/5000000000) := imul_nn (261691779/1000000000) (1330259847/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10928174473/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5599278491/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28644855573/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14447322253/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp137 rp138 h1 h2
  have hx9 : (2505343/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2516353/1048576) := imul_nn (2505343/1048576) (2516353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (613/256) (5505/1048576) (by norm_num) hx9
  have hc9 : (-1843140131/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3650556863/5000000000) := cos_encl2 _ (613/256) (isub (-1843140131/2500000000) (-3650556863/5000000000) (imul_py (-7336887681/10000000000) (-7336786569/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-35672843/10000000000) (35672843/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6756244683/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6833375311/10000000000) := sin_encl2 _ (613/256) (iadd (6756244683/10000000000) (6833375311/10000000000) (imul_nn (849345397/1250000000) (3397428409/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-38518493/10000000000) (38518493/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2395051159/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1175784251/5000000000) := imul_px (-2395051159/10000000000) (-1175784251/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (544018789/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2219891367/10000000000) := imul_nn (544018789/2500000000) (2219891367/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4266561657/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (27646839/31250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30820930729/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31114535873/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10 : (2625319/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2637017/1048576) := imul_nn (2625319/1048576) (2637017/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5139/2048) (5849/1048576) (by norm_num) hx10
  have hc10 : (-2024894979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-803352041/1000000000) := cos_encl2 _ (5139/2048) (isub (-2024894979/2500000000) (-803352041/1000000000) (imul_py (-8066612911/10000000000) (-1613297483/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6593401/2000000000) (6593401/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5865052267/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1488784003/2500000000) := sin_encl2 _ (5139/2048) (iadd (5865052267/10000000000) (1488784003/2500000000) (imul_nn (2955024083/5000000000) (5910140113/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-44995899/10000000000) (44995899/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1246562261/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2450646593/10000000000) := imul_px (-1246562261/5000000000) (-2450646593/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (894574833/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1833045143/10000000000) := imul_nn (894574833/5000000000) (1833045143/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (754999849/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6396341887/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6522016079/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4118447627/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11 : (1367139/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1373085/524288) := imul_nn (1367139/524288) (1373085/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (669/256) (2973/524288) (by norm_num) hx11
  have hc11 : (-8665178671/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-860787211/1000000000) := cos_encl2 _ (669/256) (isub (-8665178671/10000000000) (-860787211/1000000000) (imul_py (-8636594819/10000000000) (-4318227981/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7145963/2500000000) (7145963/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (311981351/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1017946221/2000000000) := sin_encl2 _ (669/256) (iadd (311981351/625000000) (1017946221/2000000000) (imul_nn (2520337919/5000000000) (5040756883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24487111/5000000000) (24487111/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2540256591/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2499927939/10000000000) := imul_px (-2540256591/10000000000) (-2499927939/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (724853609/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1492089601/10000000000) := imul_nn (724853609/5000000000) (1492089601/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3499742201/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (974103487/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34059787613/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34439670617/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp143 rp144 h1 h2
  have hx12 : (2833285/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2845819/1048576) := imul_nn (2833285/1048576) (2845819/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2773/1024) (6267/1048576) (by norm_num) hx12
  have hc12 : (-9099764579/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9049383279/10000000000) := cos_encl2 _ (2773/1024) (isub (-9099764579/10000000000) (-9049383279/10000000000) (imul_py (-1134331871/1250000000) (-907449289/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-25109611/10000000000) (25109611/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4146954827/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4255502429/10000000000) := sin_encl2 _ (2773/1024) (iadd (4146954827/10000000000) (4255502429/10000000000) (imul_nn (4201191109/10000000000) (4201266147/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27118141/5000000000) (27118141/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-127574269/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-50256921/200000000) := imul_px (-127574269/500000000) (-50256921/200000000) hp12 hc12 (by norm_num)
  have hi12 : (35985391/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (298300361/2500000000) := imul_nn (35985391/312500000) (298300361/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (948256821/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (691783949/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (281690561/80000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35632872061/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-675570263/10000000000) (-459311897/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (7658462127/2000000000) (7783555491/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (-382722807/125000000) (-150770763/50000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (1749728953/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (4152156479/5000000000) := iadd (1749728953/2500000000) (4152156479/5000000000) (iadd (9404185093/2500000000) (19229232779/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (257807323/2500000000) (377778891/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1087428957/625000000) (-3411096637/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (107956173/78125000) (894901083/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3768295149/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (1272897183/2500000000) := isub (3768295149/10000000000) (1272897183/2500000000) (isub (18086712477/10000000000) (4727494719/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1749728953/2500000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3768295149/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (131/256) (33/64) (699/640) (588021/2097152) (1749728953/2500000000) (3768295149/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (699/640) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (699/640) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2 : (198455/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199369/262144) := imul_nn (198455/262144) (199369/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (777/1024) (457/262144) (by norm_num) hx2
  have hc2 : (7244691399/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1817172993/2500000000) := cos_encl2 _ (777/1024) (isub (7244691399/10000000000) (1817172993/2500000000) (imul_nn (7256686171/10000000000) (18141743/25000000) pt76.1 hd2.1 (by norm_num)) (imul_px (-2998693/2500000000) (2998693/2500000000) pt76.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6867770913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3446541407/5000000000) := sin_encl2 _ (777/1024) (iadd (6867770913/10000000000) (3446541407/5000000000) (imul_nn (1376084327/2000000000) (1720108023/2500000000) pt76.2 hd2.1 (by norm_num)) (imul_px (-6325361/5000000000) (6325361/5000000000) pt76.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2540663333/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5111984843/10000000000) := imul_nn (2540663333/5000000000) (5111984843/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2408479917/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4847823377/10000000000) := imul_nn (2408479917/5000000000) (4847823377/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7540663333/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15111984843/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2408479917/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4847823377/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3 : (19659/16384) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (19749/16384) := imul_nn (19659/16384) (19749/16384) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2463/2048) (45/16384) (by norm_num) hx3
  have hc3 : (3573350781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3624615099/10000000000) := cos_encl2 _ (2463/2048) (isub (3573350781/10000000000) (3624615099/10000000000) (imul_nn (449872019/1250000000) (112468429/312500000) pt77.1 hd3.1 (by norm_num)) (imul_px (-25625371/10000000000) (25625371/10000000000) pt77.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9319992691/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4669898863/5000000000) := sin_encl2 _ (2463/2048) (iadd (9319992691/10000000000) (4669898863/5000000000) (imul_nn (2332469403/2500000000) (1865982561/2000000000) pt77.2 hd3.1 (by norm_num)) (imul_px (-9884921/10000000000) (9884921/10000000000) pt77.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2036684043/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (129674299/625000000) := imul_nn (2036684043/10000000000) (129674299/625000000) hp3 hc3 (by norm_num)
  have hi3 : (5312067457/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5346252509/10000000000) := imul_nn (5312067457/10000000000) (5346252509/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17118010709/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17186773627/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10129027291/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5097037943/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4 : (1587641/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1594951/1048576) := imul_nn (1587641/1048576) (1594951/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (777/512) (3655/1048576) (by norm_num) hx4
  have hc4 : (497120167/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (70842287/1250000000) := cos_encl2 _ (777/512) (isub (497120167/10000000000) (70842287/1250000000) (imul_nn (106385523/2000000000) (16622839/312500000) pt78.1 hd4.1 (by norm_num)) (imul_px (-4350931/1250000000) (4350931/1250000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983927651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993848299/5000000000) := sin_encl2 _ (777/512) (iadd (9983927651/10000000000) (4993848299/5000000000) (imul_nn (312055681/312500000) (9985842457/10000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-1854141/10000000000) (1854141/10000000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (244554609/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (87599/3125000) := imul_nn (244554609/10000000000) (87599/3125000) hp4 hc4 (by norm_num)
  have hi4 : (4911519767/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2470028201/5000000000) := imul_nn (4911519767/10000000000) (2470028201/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8681282659/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17467090427/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7520273529/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (236470817/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5 : (1843195/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1851397/1048576) := imul_nn (1843195/1048576) (1851397/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (451/256) (4101/1048576) (by norm_num) hx5
  have hc5 : (-1936045917/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232404041/1250000000) := cos_encl2 _ (451/256) (isub (-1936045917/10000000000) (-232404041/1250000000) (imul_py (-94882319/500000000) (-379526373/2000000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-38399537/10000000000) (38399537/10000000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4905399637/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4912858913/5000000000) := sin_encl2 _ (451/256) (iadd (4905399637/5000000000) (4912858913/5000000000) (imul_nn (2454555251/2500000000) (306821753/312500000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-742173/1000000000) (742173/1000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-213751973/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-815938597/10000000000) := imul_px (-213751973/2500000000) (-815938597/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1076386431/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (173571633/400000000) := imul_nn (1076386431/2500000000) (173571633/400000000) hp5 hs5 (by norm_num)
  have hS5 : (8253778713/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1665115183/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9673046391/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19473423113/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6 : (2051579/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2060805/1048576) := imul_nn (2051579/1048576) (2060805/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (251/128) (4613/1048576) (by norm_num) hx6
  have hc6 : (-1921938499/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3762465873/10000000000) := cos_encl2 _ (251/128) (isub (-1921938499/5000000000) (-3762465873/10000000000) (imul_py (-1901594919/5000000000) (-3803153033/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-1017179/250000000) (1017179/250000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (576983307/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1853057031/2000000000) := sin_encl2 _ (251/128) (iadd (576983307/625000000) (1853057031/2000000000) (imul_nn (2312116071/2500000000) (9248553783/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-4182843/2500000000) (4182843/2500000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1547443117/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-752051897/5000000000) := imul_px (-1547443117/10000000000) (-752051897/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1845263847/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1864979257/5000000000) := imul_nn (1845263847/5000000000) (1864979257/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (14960114309/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3786762009/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5759155119/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23203381627/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp107 rp108 h1 h2
  have hx7 : (2228537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2238151/1048576) := imul_nn (2228537/1048576) (2238151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2181/1024) (4807/1048576) (by norm_num) hx7
  have hc7 : (-5342983019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-263260059/500000000) := cos_encl2 _ (2181/1024) (isub (-5342983019/10000000000) (-263260059/500000000) (imul_py (-165753749/312500000) (-5304064231/10000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-38863051/10000000000) (38863051/10000000000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8452995211/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8501715781/10000000000) := sin_encl2 _ (2181/1024) (iadd (8452995211/10000000000) (8501715781/10000000000) (imul_nn (1695462191/2000000000) (8477400037/10000000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-759867/312500000) (759867/312500000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-497247547/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-121574443/625000000) := imul_px (-497247547/2500000000) (-121574443/625000000) hp7 hc7 (by norm_num)
  have hi7 : (195181181/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3164866743/10000000000) := imul_nn (195181181/625000000) (3164866743/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12971124121/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3300464237/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6539879843/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2636824837/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8 : (595295/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (597921/262144) := imul_nn (595295/262144) (597921/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4661/2048) (1313/262144) (by norm_num) hx8
  have hc8 : (-6519111347/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6442741773/10000000000) := cos_encl2 _ (4661/2048) (isub (-6519111347/10000000000) (-6442741773/10000000000) (imul_py (-810120901/1250000000) (-810110739/1250000000) pt82.1 hd8.1 (by norm_num)) (imul_px (-38144139/10000000000) (38144139/10000000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (14810593/19531250) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3824020777/5000000000) := sin_encl2 _ (4661/2048) (iadd (14810593/19531250) (3824020777/5000000000) (imul_nn (7615484821/10000000000) (7615580349/10000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-6492241/2000000000) (6492241/2000000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-453542691/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-555753823/2500000000) := imul_px (-453542691/2000000000) (-555753823/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (654115051/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2660418853/10000000000) := imul_nn (654115051/2500000000) (2660418853/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5351705333/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1372355207/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3596997447/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29028667223/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp111 rp112 h1 h2
  have hx9 : (2516047/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2527153/1048576) := imul_nn (2516047/1048576) (2527153/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4925/2048) (5553/1048576) (by norm_num) hx9
  have hc9 : (-1860439543/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7370487129/10000000000) := cos_encl2 _ (4925/2048) (isub (-1860439543/2500000000) (-7370487129/10000000000) (imul_py (-3703087289/5000000000) (-7406070723/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_px (-17791797/5000000000) (17791797/5000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (667995367/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3379245221/5000000000) := sin_encl2 _ (4925/2048) (iadd (667995367/1000000000) (3379245221/5000000000) (imul_nn (1343834989/2000000000) (6719269167/10000000000) pt83.2 hd9.1 (by norm_num)) (imul_nx (-1568851/400000000) (1568851/400000000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-609592331/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1197187699/5000000000) := imul_px (-609592331/2500000000) (-1197187699/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2170048797/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2214489559/10000000000) := imul_nn (2170048797/10000000000) (2214489559/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4132520671/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4292233129/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30946028373/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15621578391/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10 : (1318265/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1324167/524288) := imul_nn (1318265/524288) (1324167/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5161/2048) (2951/524288) (by norm_num) hx10
  have hc10 : (-8162410193/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-202418231/250000000) := cos_encl2 _ (5161/2048) (isub (-8162410193/10000000000) (-202418231/250000000) (imul_py (-4064817053/5000000000) (-8129505327/10000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-32776087/10000000000) (32776087/10000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (722162141/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5868906059/10000000000) := sin_encl2 _ (5161/2048) (iadd (722162141/1250000000) (5868906059/10000000000) (imul_nn (363940967/625000000) (1164629543/2000000000) pt84.2 hd10.1 (by norm_num)) (imul_nx (-5719793/1250000000) (5719793/1250000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-253516419/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-623061161/2500000000) := imul_px (-253516419/1000000000) (-623061161/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1778302991/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (911412201/5000000000) := imul_nn (1778302991/10000000000) (911412201/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (179058661/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3046110807/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8181082841/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (129163989/39062500) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11 : (686511/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (689489/262144) := imul_nn (686511/262144) (689489/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5375/2048) (1489/262144) (by norm_num) hx11
  have hc11 : (-8720738261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2166109907/2500000000) := cos_encl2 _ (5375/2048) (isub (-8720738261/10000000000) (-2166109907/2500000000) (imul_py (-8692659059/10000000000) (-869251883/1000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-14039601/5000000000) (14039601/5000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2446996627/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2496411537/5000000000) := sin_encl2 _ (5375/2048) (iadd (2446996627/5000000000) (2496411537/5000000000) (imul_nn (494336829/1000000000) (2471724019/5000000000) pt85.2 hd11.1 (by norm_num)) (imul_nx (-12343759/2500000000) (12343759/2500000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2580603047/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-317504669/1250000000) := imul_px (-2580603047/10000000000) (-317504669/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1434706247/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (184681819/1250000000) := imul_nn (1434706247/10000000000) (184681819/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (629854821/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1776092131/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34159037611/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4317929467/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp117 rp118 h1 h2
  have hx12 : (2845647/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2858033/1048576) := imul_nn (2845647/1048576) (2858033/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2785/1024) (6193/1048576) (by norm_num) hx12
  have hc12 : (-4573723841/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9098921853/10000000000) := cos_encl2 _ (2785/1024) (isub (-4573723841/5000000000) (-9098921853/10000000000) (imul_py (-1140408041/1250000000) (-9123105207/10000000000) pt86.1 hd12.1 (by norm_num)) (imul_px (-12091677/5000000000) (12091677/5000000000) pt86.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4040682119/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4148519451/10000000000) := sin_encl2 _ (2785/1024) (iadd (4040682119/10000000000) (4148519451/10000000000) (imul_nn (4094565077/10000000000) (4094636493/10000000000) pt86.2 hd12.1 (by norm_num)) (imul_nx (-26941479/5000000000) (26941479/5000000000) pt86.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-80933519/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-318905797/1250000000) := imul_px (-80933519/312500000) (-318905797/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (283241679/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1174550243/10000000000) := imul_nn (283241679/2500000000) (1174550243/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (559401497/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (500468943/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35292004327/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35717985979/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13 : (1468743/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1475257/524288) := imul_nn (1468743/524288) (1475257/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2875/1024) (3257/524288) (by norm_num) hx13
  have hc13 : (-2366957571/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9426920399/10000000000) := cos_encl2 _ (2875/1024) (isub (-2366957571/2500000000) (-9426920399/10000000000) (imul_py (-9447466491/10000000000) (-295227631/312500000) pt87.1 hd13.1 (by norm_num)) (imul_px (-20363793/10000000000) (20363793/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (40240763/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (66734081/200000000) := sin_encl2 _ (2875/1024) (iadd (40240763/125000000) (66734081/200000000) (imul_nn (1638975459/5000000000) (819503543/2500000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-29344939/5000000000) (29344939/5000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-643452313/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2537136681/10000000000) := imul_px (-643452313/2500000000) (-2537136681/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (866423489/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (907075803/10000000000) := imul_nn (866423489/10000000000) (907075803/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-402881551/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-307239759/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4519803477/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18312530891/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp121 rp122 h1 h2
  have hx14 : (1511179/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1517813/524288) := imul_nn (1511179/524288) (1517813/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1479/512) (3317/524288) (by norm_num) hx14
  have hc14 : (-48488441/50000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4832915793/5000000000) := cos_encl2 _ (1479/512) (isub (-48488441/50000000) (-4832915793/5000000000) (imul_py (-9681856777/10000000000) (-9681663009/10000000000) pt88.1 hd14.1 (by norm_num)) (imul_px (-15831423/10000000000) (15831423/10000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1220512369/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (80111961/312500000) := sin_encl2 _ (1479/512) (iadd (1220512369/5000000000) (80111961/312500000) (imul_nn (156392419/625000000) (1251164393/5000000000) pt88.2 hd14.1 (by norm_num)) (imul_nx (-30626983/5000000000) (30626983/5000000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2538927517/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-25046309/100000000) := imul_px (-2538927517/10000000000) (-25046309/100000000) hp14 hc14 (by norm_num)
  have hi14 : (632523537/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (134233039/2000000000) := imul_nn (632523537/10000000000) (134233039/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-569166909/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-808165939/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36790951353/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37296226977/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (986530687/5000000000) (448218941/2000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (2009130859/500000000) (20454649483/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-17772492619/5000000000) (-175324163/50000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1652673329/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8085561071/10000000000) := iadd (1652673329/2500000000) (8085561071/10000000000) (iadd (21077839277/5000000000) (43150393671/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4994439627/10000000000) (-2206671841/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-4589184179/2500000000) (-3592866343/2000000000) hM hI14 (by norm_num)
  have f3 := icmul (4427664759/5000000000) (939631273/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1786789679/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1272015879/2500000000) := isub (1786789679/5000000000) (1272015879/2500000000) (isub (1621236511/1250000000) (6971696517/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1652673329/2500000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1786789679/5000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (65/128) (131/256) (351/320) (4392401/16777216) (1652673329/2500000000) (1786789679/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (699/640) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (699/640) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp123 rp124 h1 h2
  have hx2 : (198455/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199369/262144) := imul_nn (198455/262144) (199369/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (777/1024) (457/262144) (by norm_num) hx2
  have hc2 : (7244691399/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1817172993/2500000000) := cos_encl2 _ (777/1024) (isub (7244691399/10000000000) (1817172993/2500000000) (imul_nn (7256686171/10000000000) (18141743/25000000) pt76.1 hd2.1 (by norm_num)) (imul_px (-2998693/2500000000) (2998693/2500000000) pt76.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6867770913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3446541407/5000000000) := sin_encl2 _ (777/1024) (iadd (6867770913/10000000000) (3446541407/5000000000) (imul_nn (1376084327/2000000000) (1720108023/2500000000) pt76.2 hd2.1 (by norm_num)) (imul_px (-6325361/5000000000) (6325361/5000000000) pt76.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1013517421/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1019632501/2000000000) := imul_nn (1013517421/2000000000) (1019632501/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2401967551/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1208678827/2500000000) := imul_nn (2401967551/5000000000) (1208678827/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3013517421/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3019632501/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2401967551/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1208678827/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp125 rp126 h1 h2
  have hx3 : (19659/16384) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (19749/16384) := imul_nn (19659/16384) (19749/16384) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2463/2048) (45/16384) (by norm_num) hx3
  have hc3 : (3573350781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3624615099/10000000000) := cos_encl2 _ (2463/2048) (isub (3573350781/10000000000) (3624615099/10000000000) (imul_nn (449872019/1250000000) (112468429/312500000) pt77.1 hd3.1 (by norm_num)) (imul_px (-25625371/10000000000) (25625371/10000000000) pt77.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9319992691/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4669898863/5000000000) := sin_encl2 _ (2463/2048) (iadd (9319992691/10000000000) (4669898863/5000000000) (imul_nn (2332469403/2500000000) (1865982561/2000000000) pt77.2 hd3.1 (by norm_num)) (imul_px (-9884921/10000000000) (9884921/10000000000) pt77.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (405592477/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2065903979/10000000000) := imul_nn (405592477/2000000000) (2065903979/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4132281/7812500) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2661679207/5000000000) := imul_nn (4132281/7812500) (2661679207/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1709554949/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4291016621/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5046627391/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5079036861/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4 : (1587641/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1594951/1048576) := imul_nn (1587641/1048576) (1594951/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (777/512) (3655/1048576) (by norm_num) hx4
  have hc4 : (497120167/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (70842287/1250000000) := cos_encl2 _ (777/512) (isub (497120167/10000000000) (70842287/1250000000) (imul_nn (106385523/2000000000) (16622839/312500000) pt78.1 hd4.1 (by norm_num)) (imul_px (-4350931/1250000000) (4350931/1250000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983927651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993848299/5000000000) := sin_encl2 _ (777/512) (iadd (9983927651/10000000000) (4993848299/5000000000) (imul_nn (312055681/312500000) (9985842457/10000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-1854141/10000000000) (1854141/10000000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (243233881/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (55760581/2000000000) := imul_nn (243233881/10000000000) (55760581/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4884994889/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (98267537/200000000) := imul_nn (4884994889/10000000000) (98267537/200000000) hp4 hs4 (by norm_num)
  have hS4 : (17338783371/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17442869389/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14978249671/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3767862643/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp129 rp130 h1 h2
  have hx5 : (1843195/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1851397/1048576) := imul_nn (1843195/1048576) (1851397/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (451/256) (4101/1048576) (by norm_num) hx5
  have hc5 : (-1936045917/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232404041/1250000000) := cos_encl2 _ (451/256) (isub (-1936045917/10000000000) (-232404041/1250000000) (imul_py (-94882319/500000000) (-379526373/2000000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-38399537/10000000000) (38399537/10000000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4905399637/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4912858913/5000000000) := sin_encl2 _ (451/256) (iadd (4905399637/5000000000) (4912858913/5000000000) (imul_nn (2454555251/2500000000) (306821753/312500000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-742173/1000000000) (742173/1000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-849649417/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-810824971/10000000000) := imul_px (-849649417/10000000000) (-810824971/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2139281067/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (134752993/312500000) := imul_nn (2139281067/5000000000) (134752993/312500000) hp5 hs5 (by norm_num)
  have hS5 : (8244566977/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8316022209/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3851362361/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4845886587/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp131 rp132 h1 h2
  have hx6 : (2051579/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2060805/1048576) := imul_nn (2051579/1048576) (2060805/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (251/128) (4613/1048576) (by norm_num) hx6
  have hc6 : (-1921938499/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3762465873/10000000000) := cos_encl2 _ (251/128) (isub (-1921938499/5000000000) (-3762465873/10000000000) (imul_py (-1901594919/5000000000) (-3803153033/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-1017179/250000000) (1017179/250000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (576983307/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1853057031/2000000000) := sin_encl2 _ (251/128) (iadd (576983307/625000000) (1853057031/2000000000) (imul_nn (2312116071/2500000000) (9248553783/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-4182843/2500000000) (4182843/2500000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-768325147/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1493613339/10000000000) := imul_px (-768325147/5000000000) (-1493613339/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (732957581/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3703943483/10000000000) := imul_nn (732957581/2000000000) (3703943483/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (747624183/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15138431079/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2292159971/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23087489831/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp133 rp134 h1 h2
  have hx7 : (2228537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2238151/1048576) := imul_nn (2228537/1048576) (2238151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2181/1024) (4807/1048576) (by norm_num) hx7
  have hc7 : (-5342983019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-263260059/500000000) := cos_encl2 _ (2181/1024) (isub (-5342983019/10000000000) (-263260059/500000000) (imul_py (-165753749/312500000) (-5304064231/10000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-38863051/10000000000) (38863051/10000000000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8452995211/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8501715781/10000000000) := sin_encl2 _ (2181/1024) (iadd (8452995211/10000000000) (8501715781/10000000000) (imul_nn (1695462191/2000000000) (8477400037/10000000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-759867/312500000) (759867/312500000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-493482157/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-120653841/625000000) := imul_px (-493482157/2500000000) (-120653841/625000000) hp7 hc7 (by norm_num)
  have hi7 : (309925127/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3140900899/10000000000) := imul_nn (309925127/1000000000) (3140900899/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1622319379/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13207969623/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1301042549/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2622839073/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp135 rp136 h1 h2
  have hx8 : (595295/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (597921/262144) := imul_nn (595295/262144) (597921/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4661/2048) (1313/262144) (by norm_num) hx8
  have hc8 : (-6519111347/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6442741773/10000000000) := cos_encl2 _ (4661/2048) (isub (-6519111347/10000000000) (-6442741773/10000000000) (imul_py (-810120901/1250000000) (-810110739/1250000000) pt82.1 hd8.1 (by norm_num)) (imul_px (-38144139/10000000000) (38144139/10000000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (14810593/19531250) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3824020777/5000000000) := sin_encl2 _ (4661/2048) (iadd (14810593/19531250) (3824020777/5000000000) (imul_nn (7615484821/10000000000) (7615580349/10000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-6492241/2000000000) (6492241/2000000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-562341983/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-137814461/625000000) := imul_px (-562341983/2500000000) (-137814461/625000000) hp8 hc8 (by norm_num)
  have hi8 : (324411671/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (329862049/1250000000) := imul_nn (324411671/1250000000) (329862049/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (107291871/100000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11002938247/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7154036087/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14433643561/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp137 rp138 h1 h2
  have hx9 : (2516047/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2527153/1048576) := imul_nn (2516047/1048576) (2527153/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4925/2048) (5553/1048576) (by norm_num) hx9
  have hc9 : (-1860439543/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7370487129/10000000000) := cos_encl2 _ (4925/2048) (isub (-1860439543/2500000000) (-7370487129/10000000000) (imul_py (-3703087289/5000000000) (-7406070723/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_px (-17791797/5000000000) (17791797/5000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (667995367/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3379245221/5000000000) := sin_encl2 _ (4925/2048) (iadd (667995367/1000000000) (3379245221/5000000000) (imul_nn (1343834989/2000000000) (6719269167/10000000000) pt83.2 hd9.1 (by norm_num)) (imul_nx (-1568851/400000000) (1568851/400000000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1208765359/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2373912533/10000000000) := imul_px (-1208765359/5000000000) (-2373912533/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2151503077/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2195564257/10000000000) := imul_nn (2151503077/10000000000) (2195564257/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4155828191/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4314512857/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1230705897/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31062851379/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10 : (1318265/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1324167/524288) := imul_nn (1318265/524288) (1324167/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5161/2048) (2951/524288) (by norm_num) hx10
  have hc10 : (-8162410193/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-202418231/250000000) := cos_encl2 _ (5161/2048) (isub (-8162410193/10000000000) (-202418231/250000000) (imul_py (-4064817053/5000000000) (-8129505327/10000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-32776087/10000000000) (32776087/10000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (722162141/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5868906059/10000000000) := sin_encl2 _ (5161/2048) (iadd (722162141/1250000000) (5868906059/10000000000) (imul_nn (363940967/625000000) (1164629543/2000000000) pt84.2 hd10.1 (by norm_num)) (imul_nx (-5719793/1250000000) (5719793/1250000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1256232127/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1234964307/5000000000) := imul_px (-1256232127/5000000000) (-1234964307/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1762379729/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1806502777/10000000000) := imul_nn (1762379729/10000000000) (1806502777/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (90612377/156250000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (61590971/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16265013577/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8217338539/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11 : (686511/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (689489/262144) := imul_nn (686511/262144) (689489/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5375/2048) (1489/262144) (by norm_num) hx11
  have hc11 : (-8720738261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2166109907/2500000000) := cos_encl2 _ (5375/2048) (isub (-8720738261/10000000000) (-2166109907/2500000000) (imul_py (-8692659059/10000000000) (-869251883/1000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-14039601/5000000000) (14039601/5000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2446996627/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2496411537/5000000000) := sin_encl2 _ (5375/2048) (iadd (2446996627/5000000000) (2496411537/5000000000) (imul_nn (494336829/1000000000) (2471724019/5000000000) pt85.2 hd11.1 (by norm_num)) (imul_nx (-12343759/2500000000) (12343759/2500000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1278272133/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2516356473/10000000000) := imul_px (-1278272133/5000000000) (-2516356473/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1421330419/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1463680347/10000000000) := imul_nn (1421330419/10000000000) (1463680347/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1621323931/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3642740627/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33951357573/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34333034503/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp143 rp144 h1 h2
  have hx12 : (2845647/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2858033/1048576) := imul_nn (2845647/1048576) (2858033/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2785/1024) (6193/1048576) (by norm_num) hx12
  have hc12 : (-4573723841/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9098921853/10000000000) := cos_encl2 _ (2785/1024) (isub (-4573723841/5000000000) (-9098921853/10000000000) (imul_py (-1140408041/1250000000) (-9123105207/10000000000) pt86.1 hd12.1 (by norm_num)) (imul_px (-12091677/5000000000) (12091677/5000000000) pt86.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4040682119/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4148519451/10000000000) := sin_encl2 _ (2785/1024) (iadd (4040682119/10000000000) (4148519451/10000000000) (imul_nn (4094565077/10000000000) (4094636493/10000000000) pt86.2 hd12.1 (by norm_num)) (imul_nx (-26941479/5000000000) (26941479/5000000000) pt86.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1282427629/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1263300997/5000000000) := imul_px (-1282427629/5000000000) (-1263300997/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (22440451/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1163204459/10000000000) := imul_nn (22440451/200000000) (1163204459/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (169448151/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1116138633/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35073380123/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17748119481/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp145 rp146 h1 h2
  have hx13 : (1468743/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1475257/524288) := imul_nn (1468743/524288) (1475257/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2875/1024) (3257/524288) (by norm_num) hx13
  have hc13 : (-2366957571/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9426920399/10000000000) := cos_encl2 _ (2875/1024) (isub (-2366957571/2500000000) (-9426920399/10000000000) (imul_py (-9447466491/10000000000) (-295227631/312500000) pt87.1 hd13.1 (by norm_num)) (imul_px (-20363793/10000000000) (20363793/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (40240763/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (66734081/200000000) := sin_encl2 _ (2875/1024) (iadd (40240763/125000000) (66734081/200000000) (imul_nn (1638975459/5000000000) (819503543/2500000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-29344939/5000000000) (29344939/5000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2548149883/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1255921641/5000000000) := imul_px (-2548149883/10000000000) (-1255921641/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (21444647/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (898032789/10000000000) := imul_nn (21444647/250000000) (898032789/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1870357279/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1395704649/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35931166003/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36394271751/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (676044439/10000000000) (913260391/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (613180787/156250000) (39919966827/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-33125948479/10000000000) (-16326981333/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (849208291/1250000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1022408069/1250000000) := iadd (849208291/1250000000) (1022408069/1250000000) (iadd (39919614807/10000000000) (20416613609/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2051548141/10000000000) (-1524371171/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2221330063/1250000000) (-4351039633/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (278780411/250000000) (11674426257/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1839092067/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5095052893/10000000000) := isub (1839092067/5000000000) (5095052893/10000000000) (isub (15352610391/10000000000) (16246269333/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (849208291/1250000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1839092067/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (131/256) (33/64) (351/320) (4515381/16777216) (849208291/1250000000) (1839092067/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (87/80) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (699/640) with g2 | g2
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
    rcases le_total t (699/640) with g5 | g5
    · 
      rcases le_total σ (131/256) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (131/256) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (87/80) ≤ |s.im| → |s.im| ≤ (351/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c46
end EM

#print axioms EM.RB_T120_c46.zeta_ne_zero_rect
