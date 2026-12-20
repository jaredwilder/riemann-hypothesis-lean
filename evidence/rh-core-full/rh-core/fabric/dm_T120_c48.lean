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

namespace RB_T120_c48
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

theorem pt0 : ((7280171867/10000000000) ≤ Real.cos (1547/2048) ∧ Real.cos (1547/2048) ≤ (1820042967/2500000000)) ∧ ((428474299/625000000) ≤ Real.sin (1547/2048) ∧ Real.sin (1547/2048) ≤ (1371117757/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((364904941/1000000000) ≤ Real.cos (613/512) ∧ Real.cos (613/512) ≤ (3649049411/10000000000)) ∧ ((145475747/156250000) ≤ Real.sin (613/512) ∧ Real.sin (613/512) ≤ (9310447809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((300090241/5000000000) ≤ Real.cos (1547/1024) ∧ Real.cos (1547/1024) ≤ (600180483/10000000000)) ∧ ((249549323/250000000) ≤ Real.sin (1547/1024) ∧ Real.sin (1547/1024) ≤ (9981972921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1820883811/10000000000) ≤ Real.cos (449/256) ∧ Real.cos (449/256) ≤ (-182088381/1000000000)) ∧ ((9832821677/10000000000) ≤ Real.sin (449/256) ∧ Real.sin (449/256) ≤ (4916410839/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-3726289473/10000000000) ≤ Real.cos (3999/2048) ∧ Real.cos (3999/2048) ≤ (-58223273/156250000)) ∧ ((4639902121/5000000000) ≤ Real.sin (3999/2048) ∧ Real.sin (3999/2048) ≤ (9279804243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5225245083/10000000000) ≤ Real.cos (4343/2048) ∧ Real.cos (4343/2048) ≤ (-2612622541/5000000000)) ∧ ((1705248531/2000000000) ≤ Real.sin (4343/2048) ∧ Real.sin (4343/2048) ≤ (266445083/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1281257691/2000000000) ≤ Real.cos (4641/2048) ∧ Real.cos (4641/2048) ≤ (-3203144227/5000000000)) ∧ ((7678506901/10000000000) ≤ Real.sin (4641/2048) ∧ Real.sin (4641/2048) ≤ (3839253451/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7336887681/10000000000) ≤ Real.cos (613/256) ∧ Real.cos (613/256) ≤ (-11463887/15625000)) ∧ ((6794856817/10000000000) ≤ Real.sin (613/256) ∧ Real.sin (613/256) ≤ (3397428409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8066612911/10000000000) ≤ Real.cos (5139/2048) ∧ Real.cos (5139/2048) ≤ (-806661291/1000000000)) ∧ ((369383757/625000000) ≤ Real.sin (5139/2048) ∧ Real.sin (5139/2048) ≤ (5910140113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8636594819/10000000000) ≤ Real.cos (669/256) ∧ Real.cos (669/256) ≤ (-4318297409/5000000000)) ∧ ((2520378441/5000000000) ≤ Real.sin (669/256) ∧ Real.sin (669/256) ≤ (5040756883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1134331871/1250000000) ≤ Real.cos (2773/1024) ∧ Real.cos (2773/1024) ≤ (-9074654967/10000000000)) ∧ ((2100633073/5000000000) ≤ Real.sin (2773/1024) ∧ Real.sin (2773/1024) ≤ (4201266147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9406748781/10000000000) ≤ Real.cos (5725/2048) ∧ Real.cos (5725/2048) ≤ (-470337439/500000000)) ∧ ((3393092597/10000000000) ≤ Real.sin (5725/2048) ∧ Real.sin (5725/2048) ≤ (1696546299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4824654789/5000000000) ≤ Real.cos (2945/1024) ∧ Real.cos (2945/1024) ≤ (-9649309577/10000000000)) ∧ ((164064877/625000000) ≤ Real.sin (2945/1024) ∧ Real.sin (2945/1024) ≤ (2625038033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1963849361/2000000000) ≤ Real.cos (1511/512) ∧ Real.cos (1511/512) ≤ (-2454811701/2500000000)) ∧ ((946360423/5000000000) ≤ Real.sin (1511/512) ∧ Real.sin (1511/512) ≤ (1892720847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4963978339/5000000000) ≤ Real.cos (1547/512) ∧ Real.cos (1547/512) ≤ (-9927956677/10000000000)) ∧ ((239639413/2000000000) ≤ Real.sin (1547/512) ∧ Real.sin (1547/512) ≤ (599098533/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((7256697199/10000000000) ≤ Real.cos (777/1024) ∧ Real.cos (777/1024) ≤ (18141743/25000000)) ∧ ((6880432091/10000000000) ≤ Real.sin (777/1024) ∧ Real.sin (777/1024) ≤ (1720108023/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((3598989727/10000000000) ≤ Real.cos (2463/2048) ∧ Real.cos (2463/2048) ≤ (112468429/312500000)) ∧ ((2332478201/2500000000) ≤ Real.sin (2463/2048) ∧ Real.sin (2463/2048) ≤ (1865982561/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((531930847/10000000000) ≤ Real.cos (777/512) ∧ Real.cos (777/512) ≤ (16622839/312500000)) ∧ ((1248230307/1250000000) ≤ Real.sin (777/512) ∧ Real.sin (777/512) ≤ (9985842457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-94882319/500000000) ≤ Real.cos (451/256) ∧ Real.cos (451/256) ≤ (-1897646379/10000000000)) ∧ ((1963659219/2000000000) ≤ Real.sin (451/256) ∧ Real.sin (451/256) ≤ (306821753/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-1901594919/5000000000) ≤ Real.cos (251/128) ∧ Real.cos (251/128) ≤ (-3803189837/10000000000)) ∧ ((4624276891/5000000000) ≤ Real.sin (251/128) ∧ Real.sin (251/128) ≤ (9248553783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-165753749/312500000) ≤ Real.cos (2181/1024) ∧ Real.cos (2181/1024) ≤ (-5304119967/10000000000)) ∧ ((2119350009/2500000000) ≤ Real.sin (2181/1024) ∧ Real.sin (2181/1024) ≤ (8477400037/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-810120901/1250000000) ≤ Real.cos (4661/2048) ∧ Real.cos (4661/2048) ≤ (-6480967207/10000000000)) ∧ ((1903895087/2500000000) ≤ Real.sin (4661/2048) ∧ Real.sin (4661/2048) ≤ (7615580349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-3703087289/5000000000) ≤ Real.cos (4925/2048) ∧ Real.cos (4925/2048) ≤ (-7406174577/10000000000)) ∧ ((3359634583/5000000000) ≤ Real.sin (4925/2048) ∧ Real.sin (4925/2048) ≤ (6719269167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-4064817053/5000000000) ≤ Real.cos (5161/2048) ∧ Real.cos (5161/2048) ≤ (-1625926821/2000000000)) ∧ ((2911573857/5000000000) ≤ Real.sin (5161/2048) ∧ Real.sin (5161/2048) ≤ (1164629543/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-8692659059/10000000000) ≤ Real.cos (5375/2048) ∧ Real.cos (5375/2048) ≤ (-4346329529/5000000000)) ∧ ((4943448037/10000000000) ≤ Real.sin (5375/2048) ∧ Real.sin (5375/2048) ≤ (2471724019/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-1140408041/1250000000) ≤ Real.cos (2785/1024) ∧ Real.cos (2785/1024) ≤ (-9123264327/10000000000)) ∧ ((1023659123/2500000000) ≤ Real.sin (2785/1024) ∧ Real.sin (2785/1024) ≤ (4094636493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-9447466491/10000000000) ≤ Real.cos (2875/1024) ∧ Real.cos (2875/1024) ≤ (-944746649/1000000000)) ∧ ((3278014171/10000000000) ≤ Real.sin (2875/1024) ∧ Real.sin (2875/1024) ≤ (819503543/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-9681856777/10000000000) ≤ Real.cos (1479/512) ∧ Real.cos (1479/512) ≤ (-1210232097/1250000000)) ∧ ((500465757/2000000000) ≤ Real.sin (1479/512) ∧ Real.sin (1479/512) ≤ (1251164393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-2460620891/2500000000) ≤ Real.cos (3035/1024) ∧ Real.cos (3035/1024) ≤ (-9842483563/10000000000)) ∧ ((110494579/625000000) ≤ Real.sin (3035/1024) ∧ Real.sin (3035/1024) ≤ (353582653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-9942890001/10000000000) ≤ Real.cos (6215/2048) ∧ Real.cos (6215/2048) ≤ (-994289/1000000)) ∧ ((533605291/5000000000) ≤ Real.sin (6215/2048) ∧ Real.sin (6215/2048) ≤ (1067210583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-4995896203/5000000000) ≤ Real.cos (6351/2048) ∧ Real.cos (6351/2048) ≤ (-1998358481/2000000000)) ∧ ((405073489/10000000000) ≤ Real.sin (6351/2048) ∧ Real.sin (6351/2048) ≤ (40507349/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (87/80) ≤ t) (h4 : t ≤ (699/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (699/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (790307/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (793821/1048576) := imul_nn (790307/1048576) (793821/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1547/2048) (1757/1048576) (by norm_num) hx2
  have hc2 : (7268674381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7291659133/10000000000) := cos_encl2 _ (1547/2048) (isub (7268674381/10000000000) (7291659133/10000000000) (imul_nn (3640080823/5000000000) (1820042967/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2297453/2000000000) (2297453/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (342169023/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1716946871/2500000000) := sin_encl2 _ (1547/2048) (iadd (342169023/500000000) (1716946871/2500000000) (imul_nn (6855579159/10000000000) (1371117757/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12198699/10000000000) (12198699/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (316056513/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2550221363/5000000000) := imul_nn (316056513/625000000) (2550221363/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4761022111/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4803948741/10000000000) := imul_nn (4761022111/10000000000) (4803948741/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (941056513/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7550221363/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4761022111/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4803948741/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1252671/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1258177/1048576) := imul_nn (1252671/1048576) (1258177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (613/512) (2753/1048576) (by norm_num) hx3
  have hc3 : (1812296287/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (367349367/1000000000) := cos_encl2 _ (613/512) (isub (1812296287/5000000000) (367349367/1000000000) (imul_nn (3649036833/10000000000) (3649049411/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24444259/10000000000) (24444259/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4650417633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4660014131/5000000000) := sin_encl2 _ (613/512) (iadd (4650417633/5000000000) (4660014131/5000000000) (imul_nn (9310415719/10000000000) (9310447809/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9580453/10000000000) (9580453/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2039463519/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (83391879/400000000) := imul_nn (2039463519/10000000000) (83391879/400000000) hp3 hc3 (by norm_num)
  have hi3 : (5233336943/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2644671323/5000000000) := imul_nn (5233336943/10000000000) (2644671323/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17096367727/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17185239701/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4997179527/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10093291387/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (790307/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (793821/524288) := imul_nn (790307/524288) (793821/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1547/1024) (1757/524288) (by norm_num) hx4
  have hc4 : (17710169/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (316816093/5000000000) := cos_encl2 _ (1547/1024) (isub (17710169/312500000) (316816093/5000000000) (imul_nn (600177111/10000000000) (600180483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33451703/10000000000) (33451703/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (19492003/19531250) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9983984253/10000000000) := sin_encl2 _ (1547/1024) (iadd (19492003/19531250) (9983984253/10000000000) (imul_nn (2495479217/2500000000) (9981972921/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-502833/2500000000) (502833/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (3428797/125000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (12401099/400000000) := imul_nn (3428797/125000000) (12401099/400000000) hp4 hc4 (by norm_num)
  have hi4 : (4830426831/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (122125639/250000000) := imul_nn (4830426831/10000000000) (122125639/250000000) hp4 hs4 (by norm_num)
  have hS4 : (17370671487/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2186908397/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2964957177/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14978316947/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (458753/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (460799/262144) := imul_nn (458753/262144) (460799/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (449/256) (1023/262144) (by norm_num) hx5
  have hc5 : (-929627881/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1782497993/10000000000) := cos_encl2 _ (449/256) (isub (-929627881/5000000000) (-1782497993/10000000000) (imul_py (-1820883811/10000000000) (-227608743/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38371951/10000000000) (38371951/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4912820461/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (245998189/250000000) := sin_encl2 _ (449/256) (iadd (4912820461/5000000000) (245998189/250000000) (imul_nn (2458186701/2500000000) (4916410839/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3552941/5000000000) (3552941/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-162167149/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-153529483/2000000000) := imul_px (-162167149/2000000000) (-153529483/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (2115746521/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4291268129/10000000000) := imul_nn (2115746521/5000000000) (4291268129/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8279917871/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16727619761/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19056278927/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4817396269/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1021489/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025999/524288) := imul_nn (1021489/524288) (1025999/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3999/2048) (2255/524288) (by norm_num) hx6
  have hc6 : (-941550643/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1843170953/5000000000) := cos_encl2 _ (3999/2048) (isub (-941550643/2500000000) (-1843170953/5000000000) (imul_py (-3726289473/10000000000) (-745251001/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39913099/10000000000) (39913099/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (926369137/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (116197891/125000000) := sin_encl2 _ (3999/2048) (iadd (926369137/1000000000) (116197891/125000000) (imul_nn (9279718407/10000000000) (9279804243/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-16027037/10000000000) (16027037/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1495097847/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-180381459/1250000000) := imul_px (-1495097847/10000000000) (-180381459/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (14505421/40000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (369023627/1000000000) := imul_nn (14505421/40000000) (369023627/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (3012947579/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15284568089/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22682634177/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11479910673/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1109347/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1114269/524288) := imul_nn (1109347/524288) (1114269/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4343/2048) (2461/524288) (by norm_num) hx7
  have hc7 : (-5265267139/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-259258273/500000000) := cos_encl2 _ (4343/2048) (isub (-5265267139/10000000000) (-259258273/500000000) (imul_py (-5225245083/10000000000) (-1306296879/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5002757/1250000000) (5002757/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8501621501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4275384939/5000000000) := sin_encl2 _ (4343/2048) (iadd (8501621501/10000000000) (4275384939/5000000000) (imul_nn (8526148723/10000000000) (266445083/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-12263611/5000000000) (12263611/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-193048721/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1872433497/10000000000) := imul_px (-193048721/1000000000) (-1872433497/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1535025353/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (627020489/2000000000) := imul_nn (1535025353/5000000000) (627020489/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2626850137/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (209564603/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25752684883/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26094923791/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2370921/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2381463/1048576) := imul_nn (2370921/1048576) (2381463/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4641/2048) (5271/1048576) (by norm_num) hx8
  have hc8 : (-6444886907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3183804531/5000000000) := cos_encl2 _ (4641/2048) (isub (-6444886907/10000000000) (-3183804531/5000000000) (imul_py (-1281257691/2000000000) (-3203103757/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-9649613/2500000000) (9649613/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1529241329/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (60239923/78125000) := sin_encl2 _ (4641/2048) (iadd (1529241329/2000000000) (60239923/78125000) (imul_nn (7678409887/10000000000) (3839253451/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16101621/5000000000) (16101621/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2205767471/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2144198799/10000000000) := imul_px (-2205767471/10000000000) (-2144198799/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (10298991/40000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2638996441/10000000000) := imul_nn (10298991/40000000) (2638996441/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5464241607/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11267935793/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28327432633/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3591740029/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2505343/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2516353/1048576) := imul_nn (2505343/1048576) (2516353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (613/256) (5505/1048576) (by norm_num) hx9
  have hc9 : (-1843140131/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3650556863/5000000000) := cos_encl2 _ (613/256) (isub (-1843140131/2500000000) (-3650556863/5000000000) (imul_py (-7336887681/10000000000) (-7336786569/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-35672843/10000000000) (35672843/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6756244683/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6833375311/10000000000) := sin_encl2 _ (613/256) (iadd (6756244683/10000000000) (6833375311/10000000000) (imul_nn (849345397/1250000000) (3397428409/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-38518493/10000000000) (38518493/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2374582537/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-577886569/2500000000) := imul_px (-2374582537/10000000000) (-577886569/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (2139039717/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1100459849/5000000000) := imul_nn (2139039717/10000000000) (1100459849/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8553900677/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8956389517/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (609329447/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3093483993/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2625319/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2637017/1048576) := imul_nn (2625319/1048576) (2637017/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5139/2048) (5849/1048576) (by norm_num) hx10
  have hc10 : (-2024894979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-803352041/1000000000) := cos_encl2 _ (5139/2048) (isub (-2024894979/2500000000) (-803352041/1000000000) (imul_py (-8066612911/10000000000) (-1613297483/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6593401/2000000000) (6593401/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5865052267/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1488784003/2500000000) := sin_encl2 _ (5139/2048) (iadd (5865052267/10000000000) (1488784003/2500000000) (imul_nn (2955024083/5000000000) (5910140113/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-44995899/10000000000) (44995899/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-494160127/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-30086953/125000000) := imul_px (-494160127/2000000000) (-30086953/125000000) hp10 hc10 (by norm_num)
  have hi10 : (87862627/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (908315863/5000000000) := imul_nn (87862627/500000000) (908315863/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3041550021/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6549433277/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3222372489/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4093933957/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1367139/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1373085/524288) := imul_nn (1367139/524288) (1373085/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (669/256) (2973/524288) (by norm_num) hx11
  have hc11 : (-8665178671/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-860787211/1000000000) := cos_encl2 _ (669/256) (isub (-8665178671/10000000000) (-860787211/1000000000) (imul_py (-8636594819/10000000000) (-4318227981/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7145963/2500000000) (7145963/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (311981351/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1017946221/2000000000) := sin_encl2 _ (669/256) (iadd (311981351/625000000) (1017946221/2000000000) (imul_nn (2520337919/5000000000) (5040756883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24487111/5000000000) (24487111/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-629143423/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-490706219/2000000000) := imul_px (-629143423/2500000000) (-490706219/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1422801707/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1478178799/10000000000) := imul_nn (1422801707/10000000000) (1478178799/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (71330527/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2047951091/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33646526597/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6845930091/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2833285/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2845819/1048576) := imul_nn (2833285/1048576) (2845819/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2773/1024) (6267/1048576) (by norm_num) hx12
  have hc12 : (-9099764579/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9049383279/10000000000) := cos_encl2 _ (2773/1024) (isub (-9099764579/10000000000) (-9049383279/10000000000) (imul_py (-1134331871/1250000000) (-907449289/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-25109611/10000000000) (25109611/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4146954827/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4255502429/10000000000) := sin_encl2 _ (2773/1024) (iadd (4146954827/10000000000) (4255502429/10000000000) (imul_nn (4201191109/10000000000) (4201266147/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27118141/5000000000) (27118141/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2526838717/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-49290677/200000000) := imul_px (-2526838717/10000000000) (-49290677/200000000) hp12 hc12 (by norm_num)
  have hi12 : (564696523/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (590837719/5000000000) := imul_nn (564696523/5000000000) (590837719/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1039687633/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (407842083/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34775919643/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35411325893/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2924879/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2937521/1048576) := imul_nn (2924879/1048576) (2937521/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5725/2048) (6321/1048576) (by norm_num) hx13
  have hc13 : (-9427202939/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4693061853/5000000000) := cos_encl2 _ (5725/2048) (isub (-9427202939/10000000000) (-4693061853/5000000000) (imul_py (-9406748781/10000000000) (-1175822233/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-10227079/5000000000) (10227079/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1668162707/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (344979813/1000000000) := sin_encl2 _ (5725/2048) (iadd (1668162707/5000000000) (344979813/1000000000) (imul_nn (1696515473/5000000000) (1696546299/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-14176383/2500000000) (14176383/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-78497543/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-76604867/312500000) := imul_px (-78497543/312500000) (-76604867/312500000) hp13 hc13 (by norm_num)
  have hi13 : (217835411/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (114901813/1250000000) := imul_nn (217835411/2500000000) (114901813/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1472233743/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-204996853/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35647261287/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36330540397/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3009001/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3022359/1048576) := imul_nn (3009001/1048576) (3022359/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2945/1024) (6679/1048576) (by norm_num) hx14
  have hc14 : (-2416507499/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4816196707/5000000000) := cos_encl2 _ (2945/1024) (isub (-2416507499/2500000000) (-4816196707/5000000000) (imul_py (-4824654789/5000000000) (-1206139229/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-8360209/5000000000) (8360209/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1281761313/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2686500187/10000000000) := sin_encl2 _ (2945/1024) (iadd (1281761313/5000000000) (2686500187/10000000000) (imul_nn (131249239/500000000) (2625038033/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-30731077/5000000000) (30731077/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2478997979/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-483991309/2000000000) := imul_px (-2478997979/10000000000) (-483991309/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (644036543/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (688993159/10000000000) := imul_nn (644036543/10000000000) (688993159/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1975615861/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3239943957/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3629129783/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9254883389/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (771921/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (775343/262144) := imul_nn (771921/262144) (775343/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1511/512) (1711/262144) (by norm_num) hx15
  have hc15 : (-4915800247/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9806683959/10000000000) := cos_encl2 _ (1511/512) (isub (-4915800247/5000000000) (-9806683959/10000000000) (imul_py (-1963849361/2000000000) (-613689853/625000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-12353689/10000000000) (12353689/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (914295413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1956810551/10000000000) := sin_encl2 _ (1511/512) (iadd (914295413/5000000000) (1956810551/10000000000) (imul_nn (189268053/1000000000) (1892720847/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-8011213/1250000000) (8011213/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-121666907/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2376356837/10000000000) := imul_px (-121666907/500000000) (-2376356837/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (110776087/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (484313999/10000000000) := imul_nn (110776087/2500000000) (484313999/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-3192284931/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2808150397/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (18367201089/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7500769511/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (790307/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (793821/262144) := imul_nn (790307/262144) (793821/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1547/512) (1757/262144) (by norm_num) hx16
  have hc16 : (-4967993751/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4959851429/5000000000) := cos_encl2 _ (1547/512) (isub (-4967993751/5000000000) (-4959851429/5000000000) (imul_py (-4963978339/5000000000) (-4963866841/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1003853/1250000000) (1003853/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (226325757/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1264738433/10000000000) := sin_encl2 _ (1547/512) (iadd (226325757/2000000000) (1264738433/10000000000) (imul_nn (149771269/1250000000) (599098533/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66541367/10000000000) (66541367/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1189342587/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1161948417/5000000000) := imul_px (-1189342587/5000000000) (-1161948417/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (265107593/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (37847453/1250000000) := imul_nn (265107593/10000000000) (37847453/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-2190813759/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1985049407/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (36999509771/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (37806627179/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (236500027/625000000) (4244701659/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (64379147/16000000) (41291925623/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-1189342587/312500000) (-1161948417/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (5962004523/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (4177138969/5000000000) := iadd (5962004523/10000000000) (4177138969/5000000000) (iadd (44020967307/10000000000) (22768313641/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-957111761/1000000000) (-215874123/250000000) hT hS16 (by norm_num)
  have f2 := imul_py (-228907313/125000000) (-141060631/80000000) hM hI16 (by norm_num)
  have f3 := icmul (265107593/625000000) (37847453/78125000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3216987281/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (679487329/1250000000) := isub (3216987281/10000000000) (679487329/1250000000) (isub (1612292253/2000000000) (241940503/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5962004523/10000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3216987281/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (33/64) (67/128) (699/640) (2008241/8388608) (5962004523/10000000000) (3216987281/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (699/640) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (699/640) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (198455/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199369/262144) := imul_nn (198455/262144) (199369/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (777/1024) (457/262144) (by norm_num) hx2
  have hc2 : (7244691399/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1817172993/2500000000) := cos_encl2 _ (777/1024) (isub (7244691399/10000000000) (1817172993/2500000000) (imul_nn (7256686171/10000000000) (18141743/25000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-2998693/2500000000) (2998693/2500000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6867770913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3446541407/5000000000) := sin_encl2 _ (777/1024) (iadd (6867770913/10000000000) (3446541407/5000000000) (imul_nn (1376084327/2000000000) (1720108023/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_px (-6325361/5000000000) (6325361/5000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5040218959/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2542188713/5000000000) := imul_nn (5040218959/10000000000) (2542188713/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4777990843/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1205410643/2500000000) := imul_nn (4777990843/10000000000) (1205410643/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15040218959/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7542188713/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4777990843/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1205410643/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (19659/16384) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (19749/16384) := imul_nn (19659/16384) (19749/16384) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2463/2048) (45/16384) (by norm_num) hx3
  have hc3 : (3573350781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3624615099/10000000000) := cos_encl2 _ (2463/2048) (isub (3573350781/10000000000) (3624615099/10000000000) (imul_nn (449872019/1250000000) (112468429/312500000) pt46.1 hd3.1 (by norm_num)) (imul_px (-25625371/10000000000) (25625371/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9319992691/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4669898863/5000000000) := sin_encl2 _ (2463/2048) (iadd (9319992691/10000000000) (4669898863/5000000000) (imul_nn (2332469403/2500000000) (1865982561/2000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-9884921/10000000000) (9884921/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2010631101/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1028528599/5000000000) := imul_nn (2010631101/10000000000) (1028528599/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (209764653/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5300562297/10000000000) := imul_nn (209764653/400000000) (5300562297/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (852542503/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (66958729/39062500) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (313190849/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10122204869/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1587641/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1594951/1048576) := imul_nn (1587641/1048576) (1594951/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (777/512) (3655/1048576) (by norm_num) hx4
  have hc4 : (497120167/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (70842287/1250000000) := cos_encl2 _ (777/512) (isub (497120167/10000000000) (70842287/1250000000) (imul_nn (106385523/2000000000) (16622839/312500000) pt47.1 hd4.1 (by norm_num)) (imul_px (-4350931/1250000000) (4350931/1250000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983927651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993848299/5000000000) := sin_encl2 _ (777/512) (iadd (9983927651/10000000000) (4993848299/5000000000) (imul_nn (312055681/312500000) (9985842457/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-1854141/10000000000) (1854141/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (240613759/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (277297219/10000000000) := imul_nn (240613759/10000000000) (277297219/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4832373597/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4886841959/10000000000) := imul_nn (4832373597/10000000000) (4886841959/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17291463819/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17418731843/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2970896153/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3752261707/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1843195/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1851397/1048576) := imul_nn (1843195/1048576) (1851397/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (451/256) (4101/1048576) (by norm_num) hx5
  have hc5 : (-1936045917/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232404041/1250000000) := cos_encl2 _ (451/256) (isub (-1936045917/10000000000) (-232404041/1250000000) (imul_py (-94882319/500000000) (-379526373/2000000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-38399537/10000000000) (38399537/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4905399637/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4912858913/5000000000) := sin_encl2 _ (451/256) (iadd (4905399637/5000000000) (4912858913/5000000000) (imul_nn (2454555251/2500000000) (306821753/312500000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-742173/1000000000) (742173/1000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-844324523/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-800693687/10000000000) := imul_px (-844324523/10000000000) (-800693687/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1056275341/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2142535577/5000000000) := imul_nn (1056275341/2500000000) (2142535577/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (513973103/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4154509539/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19079582129/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9647058991/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2051579/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2060805/1048576) := imul_nn (2051579/1048576) (2060805/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (251/128) (4613/1048576) (by norm_num) hx6
  have hc6 : (-1921938499/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3762465873/10000000000) := cos_encl2 _ (251/128) (isub (-1921938499/5000000000) (-3762465873/10000000000) (imul_py (-1901594919/5000000000) (-3803153033/10000000000) pt49.1 hd6.1 (by norm_num)) (imul_px (-1017179/250000000) (1017179/250000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (576983307/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1853057031/2000000000) := sin_encl2 _ (251/128) (iadd (576983307/625000000) (1853057031/2000000000) (imul_nn (2312116071/2500000000) (9248553783/10000000000) pt49.2 hd6.1 (by norm_num)) (imul_nx (-4182843/2500000000) (4182843/2500000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-30518657/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1472851083/10000000000) := imul_px (-30518657/200000000) (-1472851083/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (451730603/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (57470471/156250000) := imul_nn (451730603/1250000000) (57470471/156250000) hp6 hs6 (by norm_num)
  have hS6 : (7460603223/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15145187073/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22693426953/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11486114063/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2228537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2238151/1048576) := imul_nn (2228537/1048576) (2238151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2181/1024) (4807/1048576) (by norm_num) hx7
  have hc7 : (-5342983019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-263260059/500000000) := cos_encl2 _ (2181/1024) (isub (-5342983019/10000000000) (-263260059/500000000) (imul_py (-165753749/312500000) (-5304064231/10000000000) pt50.1 hd7.1 (by norm_num)) (imul_px (-38863051/10000000000) (38863051/10000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8452995211/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8501715781/10000000000) := sin_encl2 _ (2181/1024) (iadd (8452995211/10000000000) (8501715781/10000000000) (imul_nn (1695462191/2000000000) (8477400037/10000000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-759867/312500000) (759867/312500000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-979490699/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-47533387/250000000) := imul_px (-979490699/5000000000) (-47533387/250000000) hp7 hc7 (by norm_num)
  have hi7 : (1526245547/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (124684679/400000000) := imul_nn (1526245547/5000000000) (124684679/400000000) hp7 hs7 (by norm_num)
  have hS7 : (1620278131/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13243851593/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25745918047/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26089345101/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (595295/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (597921/262144) := imul_nn (595295/262144) (597921/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4661/2048) (1313/262144) (by norm_num) hx8
  have hc8 : (-6519111347/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6442741773/10000000000) := cos_encl2 _ (4661/2048) (isub (-6519111347/10000000000) (-6442741773/10000000000) (imul_py (-810120901/1250000000) (-810110739/1250000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-38144139/10000000000) (38144139/10000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (14810593/19531250) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3824020777/5000000000) := sin_encl2 _ (4661/2048) (iadd (14810593/19531250) (3824020777/5000000000) (imul_nn (7615484821/10000000000) (7615580349/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_nx (-6492241/2000000000) (6492241/2000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1115585421/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-542374659/2500000000) := imul_px (-1115585421/5000000000) (-542374659/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1276735897/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (654387017/2500000000) := imul_nn (1276735897/5000000000) (654387017/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (5365527103/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11074352957/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28299389841/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28706893169/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2516047/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2527153/1048576) := imul_nn (2516047/1048576) (2527153/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4925/2048) (5553/1048576) (by norm_num) hx9
  have hc9 : (-1860439543/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7370487129/10000000000) := cos_encl2 _ (4925/2048) (isub (-1860439543/2500000000) (-7370487129/10000000000) (imul_py (-3703087289/5000000000) (-7406070723/10000000000) pt52.1 hd9.1 (by norm_num)) (imul_px (-17791797/5000000000) (17791797/5000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (667995367/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3379245221/5000000000) := sin_encl2 _ (4925/2048) (iadd (667995367/1000000000) (3379245221/5000000000) (imul_nn (1343834989/2000000000) (6719269167/10000000000) pt52.2 hd9.1 (by norm_num)) (imul_nx (-1568851/400000000) (1568851/400000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2396869981/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-93340401/400000000) := imul_px (-2396869981/10000000000) (-93340401/400000000) hp9 hc9 (by norm_num)
  have hi9 : (2114885839/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2176800493/10000000000) := imul_nn (2114885839/10000000000) (2176800493/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (333367369/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2185210733/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (190089223/62500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15441846831/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1318265/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1324167/524288) := imul_nn (1318265/524288) (1324167/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5161/2048) (2951/524288) (by norm_num) hx10
  have hc10 : (-8162410193/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-202418231/250000000) := cos_encl2 _ (5161/2048) (isub (-8162410193/10000000000) (-202418231/250000000) (imul_py (-4064817053/5000000000) (-8129505327/10000000000) pt53.1 hd10.1 (by norm_num)) (imul_px (-32776087/10000000000) (32776087/10000000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (722162141/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5868906059/10000000000) := sin_encl2 _ (5161/2048) (iadd (722162141/1250000000) (5868906059/10000000000) (imul_nn (363940967/625000000) (1164629543/2000000000) pt53.2 hd10.1 (by norm_num)) (imul_nx (-5719793/1250000000) (5719793/1250000000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-497993439/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1212947249/5000000000) := imul_px (-497993439/2000000000) (-1212947249/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1730959861/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (71613081/400000000) := imul_nn (1730959861/10000000000) (71613081/400000000) hp10 hs10 (by norm_num)
  have hS10 : (584421703/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3157474217/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32145235541/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32674020687/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (686511/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (689489/262144) := imul_nn (686511/262144) (689489/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5375/2048) (1489/262144) (by norm_num) hx11
  have hc11 : (-8720738261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2166109907/2500000000) := cos_encl2 _ (5375/2048) (isub (-8720738261/10000000000) (-2166109907/2500000000) (imul_py (-8692659059/10000000000) (-869251883/1000000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-14039601/5000000000) (14039601/5000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2446996627/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2496411537/5000000000) := sin_encl2 _ (5375/2048) (iadd (2446996627/5000000000) (2496411537/5000000000) (imul_nn (494336829/1000000000) (2471724019/5000000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-12343759/2500000000) (12343759/2500000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2532709517/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-308706841/1250000000) := imul_px (-2532709517/10000000000) (-308706841/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (34873789/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (290006881/2000000000) := imul_nn (34873789/250000000) (290006881/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (3311507513/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1922646853/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33540187101/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8531013773/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2845647/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2858033/1048576) := imul_nn (2845647/1048576) (2858033/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2785/1024) (6193/1048576) (by norm_num) hx12
  have hc12 : (-4573723841/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9098921853/10000000000) := cos_encl2 _ (2785/1024) (isub (-4573723841/5000000000) (-9098921853/10000000000) (imul_py (-1140408041/1250000000) (-9123105207/10000000000) pt55.1 hd12.1 (by norm_num)) (imul_px (-12091677/5000000000) (12091677/5000000000) pt55.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4040682119/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4148519451/10000000000) := sin_encl2 _ (2785/1024) (iadd (4040682119/10000000000) (4148519451/10000000000) (imul_nn (4094565077/10000000000) (4094636493/10000000000) pt55.2 hd12.1 (by norm_num)) (imul_nx (-26941479/5000000000) (26941479/5000000000) pt55.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-508015889/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1239012661/5000000000) := imul_px (-508015889/2000000000) (-1239012661/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (220090089/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (143996027/1250000000) := imul_nn (220090089/2000000000) (143996027/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (192857017/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (42727137/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17320318773/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8819005827/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1468743/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1475257/524288) := imul_nn (1468743/524288) (1475257/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2875/1024) (3257/524288) (by norm_num) hx13
  have hc13 : (-2366957571/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9426920399/10000000000) := cos_encl2 _ (2875/1024) (isub (-2366957571/2500000000) (-9426920399/10000000000) (imul_py (-9447466491/10000000000) (-295227631/312500000) pt56.1 hd13.1 (by norm_num)) (imul_px (-20363793/10000000000) (20363793/10000000000) pt56.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (40240763/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (66734081/200000000) := sin_encl2 _ (2875/1024) (iadd (40240763/125000000) (66734081/200000000) (imul_nn (1638975459/5000000000) (819503543/2500000000) pt56.2 hd13.1 (by norm_num)) (imul_nx (-29344939/5000000000) (29344939/5000000000) pt56.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1261373359/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2462010537/10000000000) := imul_px (-1261373359/5000000000) (-2462010537/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (840768169/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (222270017/2500000000) := imul_nn (840768169/10000000000) (222270017/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-35026373/200000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1094742153/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7096281143/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2260318961/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1511179/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1517813/524288) := imul_nn (1511179/524288) (1517813/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1479/512) (3317/524288) (by norm_num) hx14
  have hc14 : (-48488441/50000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4832915793/5000000000) := cos_encl2 _ (1479/512) (isub (-48488441/50000000) (-4832915793/5000000000) (imul_py (-9681856777/10000000000) (-9681663009/10000000000) pt57.1 hd14.1 (by norm_num)) (imul_px (-15831423/10000000000) (15831423/10000000000) pt57.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1220512369/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (80111961/312500000) := sin_encl2 _ (1479/512) (iadd (1220512369/5000000000) (80111961/312500000) (imul_nn (156392419/625000000) (1251164393/5000000000) pt57.2 hd14.1 (by norm_num)) (imul_nx (-30626983/5000000000) (30626983/5000000000) pt57.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2487117199/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2428357253/10000000000) := imul_px (-2487117199/10000000000) (-2428357253/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (613261267/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (82183643/1250000000) := imul_nn (613261267/10000000000) (82183643/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-4238435849/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1761549703/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18047333491/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (920564313/250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3100997/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3114683/1048576) := imul_nn (3100997/1048576) (3114683/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3035/1024) (6843/1048576) (by norm_num) hx15
  have hc15 : (-1970804191/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9830736583/10000000000) := cos_encl2 _ (3035/1024) (isub (-1970804191/2000000000) (-9830736583/10000000000) (imul_py (-2460620891/2500000000) (-4921136987/5000000000) pt58.1 hd15.1 (by norm_num)) (imul_px (-11537391/10000000000) (11537391/10000000000) pt58.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (851821817/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (57254539/312500000) := sin_encl2 _ (3035/1024) (iadd (851821817/5000000000) (57254539/312500000) (imul_nn (1767875617/10000000000) (353582653/2000000000) pt58.2 hd15.1 (by norm_num)) (imul_nx (-64231983/10000000000) (64231983/10000000000) pt58.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2438887243/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2382185271/10000000000) := imul_px (-2438887243/10000000000) (-2382185271/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (41282713/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (453459121/10000000000) := imul_nn (41282713/1000000000) (453459121/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1669330773/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5905284677/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1140859191/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (37276031641/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (198453/65536) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (199307/65536) := imul_nn (198453/65536) (199307/65536) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6215/2048) (427/65536) (by norm_num) hx16
  have hc16 : (-1989968683/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9935725539/10000000000) := cos_encl2 _ (6215/2048) (isub (-1989968683/2000000000) (-9935725539/10000000000) (imul_py (-9942890001/10000000000) (-9942678953/10000000000) pt59.1 hd16.1 (by norm_num)) (imul_px (-3476707/5000000000) (3476707/5000000000) pt59.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (200481/2000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (141499189/1250000000) := sin_encl2 _ (6215/2048) (iadd (200481/2000000) (141499189/1250000000) (imul_nn (1067187929/10000000000) (1067210583/10000000000) pt59.2 hd16.1 (by norm_num)) (imul_nx (-64782929/10000000000) (64782929/10000000000) pt59.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2382002293/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-29095631/125000000) := imul_px (-2382002293/10000000000) (-29095631/125000000) hp16 hc16 (by norm_num)
  have hi16 : (29354279/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (6775009/250000000) := imul_nn (29354279/1250000000) (6775009/250000000) hp16 hs16 (by norm_num)
  have hS16 : (-1811865077/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-8232935157/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4592791043/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (37547032001/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp61 rp62 h1 h2
  have hx17 : (3244713/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3258711/1048576) := imul_nn (3244713/1048576) (3258711/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6351/2048) (6999/1048576) (by norm_num) hx17
  have hc17 : (-9994496177/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4994433027/5000000000) := cos_encl2 _ (6351/2048) (isub (-9994496177/10000000000) (-4994433027/5000000000) (imul_py (-4995896203/5000000000) (-399662793/400000000) pt60.1 hd17.1 (by norm_num)) (imul_px (-2703771/10000000000) (2703771/10000000000) pt60.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (338371583/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (117941593/2500000000) := sin_encl2 _ (6351/2048) (iadd (338371583/10000000000) (117941593/2500000000) (imul_nn (81012893/2000000000) (40507349/1000000000) pt60.2 hd17.1 (by norm_num)) (imul_nx (-33346441/5000000000) (33346441/5000000000) pt60.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1159527133/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-226700639/1000000000) := imul_px (-1159527133/5000000000) (-226700639/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (19198639/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (10946543/1000000000) := imul_nn (19198639/2500000000) (10946543/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (-11378379651/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-10499941547/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (368191229/100000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (37656497431/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (5003878393/10000000000) (1377850661/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (628334153/156250000) (2065223531/500000000) hT hI17 (by norm_num)
  have e3 := icmul (-19711961261/5000000000) (-3853910863/1000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (5793341663/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (4138382317/5000000000) := iadd (5793341663/10000000000) (4138382317/5000000000) (iadd (9043452837/2000000000) (2925992079/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-624033009/500000000) (-2866976227/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-2279983243/1250000000) (-17546613257/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (326376863/2500000000) (186091231/1000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3205040767/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (341653349/625000000) := isub (3205040767/10000000000) (341653349/625000000) (isub (5065953077/10000000000) (1692990259/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5793341663/10000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3205040767/10000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (33/64) (67/128) (351/320) (1946435/8388608) (5793341663/10000000000) (3205040767/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (87/80) ≤ t) (h4 : t ≤ (699/640)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (699/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2 : (790307/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (793821/1048576) := imul_nn (790307/1048576) (793821/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1547/2048) (1757/1048576) (by norm_num) hx2
  have hc2 : (7268674381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7291659133/10000000000) := cos_encl2 _ (1547/2048) (isub (7268674381/10000000000) (7291659133/10000000000) (imul_nn (3640080823/5000000000) (1820042967/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2297453/2000000000) (2297453/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (342169023/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1716946871/2500000000) := sin_encl2 _ (1547/2048) (iadd (342169023/500000000) (1716946871/2500000000) (imul_nn (6855579159/10000000000) (1371117757/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12198699/10000000000) (12198699/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2514797033/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5072897151/10000000000) := imul_nn (2514797033/5000000000) (5072897151/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4735309899/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4778004419/10000000000) := imul_nn (4735309899/10000000000) (4778004419/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7514797033/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15072897151/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4735309899/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4778004419/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp65 rp66 h1 h2
  have hx3 : (1252671/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1258177/1048576) := imul_nn (1252671/1048576) (1258177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (613/512) (2753/1048576) (by norm_num) hx3
  have hc3 : (1812296287/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (367349367/1000000000) := cos_encl2 _ (613/512) (isub (1812296287/5000000000) (367349367/1000000000) (imul_nn (3649036833/10000000000) (3649049411/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24444259/10000000000) (24444259/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4650417633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4660014131/5000000000) := sin_encl2 _ (613/512) (iadd (4650417633/5000000000) (4660014131/5000000000) (imul_nn (9310415719/10000000000) (9310447809/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9580453/10000000000) (9580453/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2022033853/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2066979983/10000000000) := imul_nn (2022033853/10000000000) (2066979983/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2594305897/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2622069559/5000000000) := imul_nn (2594305897/5000000000) (2622069559/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17051627919/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8569938567/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9923921693/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10022143537/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4 : (790307/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (793821/524288) := imul_nn (790307/524288) (793821/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1547/1024) (1757/524288) (by norm_num) hx4
  have hc4 : (17710169/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (316816093/5000000000) := cos_encl2 _ (1547/1024) (isub (17710169/312500000) (316816093/5000000000) (imul_nn (600177111/10000000000) (600180483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33451703/10000000000) (33451703/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (19492003/19531250) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9983984253/10000000000) := sin_encl2 _ (1547/1024) (iadd (19492003/19531250) (9983984253/10000000000) (imul_nn (2495479217/2500000000) (9981972921/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-502833/2500000000) (502833/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (271348969/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (306687853/10000000000) := imul_nn (271348969/10000000000) (306687853/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4778393629/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4832403969/10000000000) := imul_nn (4778393629/10000000000) (4832403969/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2165372111/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17446564987/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7351157661/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7427273753/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5 : (458753/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (460799/262144) := imul_nn (458753/262144) (460799/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (449/256) (1023/262144) (by norm_num) hx5
  have hc5 : (-929627881/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1782497993/10000000000) := cos_encl2 _ (449/256) (isub (-929627881/5000000000) (-1782497993/10000000000) (imul_py (-1820883811/10000000000) (-227608743/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38371951/10000000000) (38371951/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4912820461/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (245998189/250000000) := sin_encl2 _ (449/256) (iadd (4912820461/5000000000) (245998189/250000000) (imul_nn (2458186701/2500000000) (4916410839/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3552941/5000000000) (3552941/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-400352167/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-379027801/5000000000) := imul_px (-400352167/5000000000) (-379027801/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4178620213/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4237648633/10000000000) := imul_nn (4178620213/10000000000) (4237648633/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8261136277/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3337701877/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3776187107/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19092196139/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6 : (1021489/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025999/524288) := imul_nn (1021489/524288) (1025999/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3999/2048) (2255/524288) (by norm_num) hx6
  have hc6 : (-941550643/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1843170953/5000000000) := cos_encl2 _ (3999/2048) (isub (-941550643/2500000000) (-1843170953/5000000000) (imul_py (-3726289473/10000000000) (-745251001/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39913099/10000000000) (39913099/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (926369137/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (116197891/125000000) := sin_encl2 _ (3999/2048) (iadd (926369137/1000000000) (116197891/125000000) (imul_nn (9279718407/10000000000) (9279804243/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-16027037/10000000000) (16027037/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1474314971/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1422992491/10000000000) := imul_px (-1474314971/10000000000) (-1422992491/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (715189399/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1819469739/5000000000) := imul_nn (715189399/2000000000) (1819469739/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15047957583/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7632758447/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2245688253/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22731135617/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7 : (1109347/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1114269/524288) := imul_nn (1109347/524288) (1114269/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4343/2048) (2461/524288) (by norm_num) hx7
  have hc7 : (-5265267139/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-259258273/500000000) := cos_encl2 _ (4343/2048) (isub (-5265267139/10000000000) (-259258273/500000000) (imul_py (-5225245083/10000000000) (-1306296879/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5002757/1250000000) (5002757/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8501621501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4275384939/5000000000) := sin_encl2 _ (4343/2048) (iadd (8501621501/10000000000) (4275384939/5000000000) (imul_nn (8526148723/10000000000) (266445083/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-12263611/5000000000) (12263611/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1901360869/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-368836651/2000000000) := imul_px (-1901360869/10000000000) (-368836651/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (755932869/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (15439007/50000000) := imul_nn (755932869/2500000000) (15439007/50000000) hp7 hs7 (by norm_num)
  have hS7 : (6573298357/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13421333639/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12740307003/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25818937017/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8 : (2370921/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2381463/1048576) := imul_nn (2370921/1048576) (2381463/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4641/2048) (5271/1048576) (by norm_num) hx8
  have hc8 : (-6444886907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3183804531/5000000000) := cos_encl2 _ (4641/2048) (isub (-6444886907/10000000000) (-3183804531/5000000000) (imul_py (-1281257691/2000000000) (-3203103757/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-9649613/2500000000) (9649613/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1529241329/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (60239923/78125000) := sin_encl2 _ (4641/2048) (iadd (1529241329/2000000000) (60239923/78125000) (imul_nn (7678409887/10000000000) (3839253451/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16101621/5000000000) (16101621/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-21702229/100000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2109646321/10000000000) := imul_px (-21702229/100000000) (-2109646321/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1266628617/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (519294131/2000000000) := imul_nn (1266628617/5000000000) (519294131/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (5488186907/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5655843659/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (700346781/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3551925959/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9 : (2505343/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2516353/1048576) := imul_nn (2505343/1048576) (2516353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (613/256) (5505/1048576) (by norm_num) hx9
  have hc9 : (-1843140131/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3650556863/5000000000) := cos_encl2 _ (613/256) (isub (-1843140131/2500000000) (-3650556863/5000000000) (imul_py (-7336887681/10000000000) (-7336786569/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-35672843/10000000000) (35672843/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6756244683/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6833375311/10000000000) := sin_encl2 _ (613/256) (iadd (6756244683/10000000000) (6833375311/10000000000) (imul_nn (849345397/1250000000) (3397428409/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-38518493/10000000000) (38518493/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-291771083/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2272205107/10000000000) := imul_px (-291771083/1250000000) (-2272205107/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2102634509/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (135216341/625000000) := imul_nn (2102634509/10000000000) (135216341/625000000) hp9 hs9 (by norm_num)
  have hS9 : (172844103/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9039482211/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30116505749/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3822358641/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10 : (2625319/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2637017/1048576) := imul_nn (2625319/1048576) (2637017/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5139/2048) (5849/1048576) (by norm_num) hx10
  have hc10 : (-2024894979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-803352041/1000000000) := cos_encl2 _ (5139/2048) (isub (-2024894979/2500000000) (-803352041/1000000000) (imul_py (-8066612911/10000000000) (-1613297483/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6593401/2000000000) (6593401/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5865052267/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1488784003/2500000000) := sin_encl2 _ (5139/2048) (iadd (5865052267/10000000000) (1488784003/2500000000) (imul_nn (2955024083/5000000000) (5910140113/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-44995899/10000000000) (44995899/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-303343877/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-295505559/1250000000) := imul_px (-303343877/1250000000) (-295505559/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1725923839/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1784244679/10000000000) := imul_nn (1725923839/10000000000) (1784244679/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3107727067/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6675437739/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7960607397/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32363113807/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11 : (1367139/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1373085/524288) := imul_nn (1367139/524288) (1373085/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (669/256) (2973/524288) (by norm_num) hx11
  have hc11 : (-8665178671/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-860787211/1000000000) := cos_encl2 _ (669/256) (isub (-8665178671/10000000000) (-860787211/1000000000) (imul_py (-8636594819/10000000000) (-4318227981/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7145963/2500000000) (7145963/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (311981351/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1017946221/2000000000) := sin_encl2 _ (669/256) (iadd (311981351/625000000) (1017946221/2000000000) (imul_nn (2520337919/5000000000) (5040756883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24487111/5000000000) (24487111/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2469867963/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1203997847/5000000000) := imul_px (-2469867963/10000000000) (-1203997847/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (698197873/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (181343113/1250000000) := imul_nn (698197873/5000000000) (181343113/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (3745586171/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (853488409/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16619412667/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33813858711/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12 : (2833285/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2845819/1048576) := imul_nn (2833285/1048576) (2845819/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2773/1024) (6267/1048576) (by norm_num) hx12
  have hc12 : (-9099764579/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9049383279/10000000000) := cos_encl2 _ (2773/1024) (isub (-9099764579/10000000000) (-9049383279/10000000000) (imul_py (-1134331871/1250000000) (-907449289/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-25109611/10000000000) (25109611/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4146954827/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4255502429/10000000000) := sin_encl2 _ (2773/1024) (iadd (4146954827/10000000000) (4255502429/10000000000) (imul_nn (4201191109/10000000000) (4201266147/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27118141/5000000000) (27118141/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-495651509/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-302143809/1250000000) := imul_px (-495651509/2000000000) (-302143809/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (55383961/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1158956467/10000000000) := imul_nn (55383961/500000000) (1158956467/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (633664313/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1850291573/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17173252277/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17486407589/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-440889789/5000000000) (-594060293/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (18675911851/5000000000) (19098435789/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1486954527/500000000) (-906431427/312500000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (420684599/625000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8597005621/10000000000) := iadd (420684599/625000000) (8597005621/10000000000) (iadd (9117511031/2500000000) (7520562257/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34455497/250000000) (126304083/625000000) hT hS12 (by norm_num)
  have f2 := imul_py (-8333366117/5000000000) (-16099924009/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (166151883/125000000) (3476869401/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (714133257/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2697723461/5000000000) := isub (714133257/2000000000) (2697723461/5000000000) (isub (17478143889/10000000000) (9343798781/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (420684599/625000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (714133257/2000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (67/128) (17/32) (699/640) (2284579/8388608) (420684599/625000000) (714133257/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (699/640) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (699/640) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2 : (198455/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199369/262144) := imul_nn (198455/262144) (199369/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (777/1024) (457/262144) (by norm_num) hx2
  have hc2 : (7244691399/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1817172993/2500000000) := cos_encl2 _ (777/1024) (isub (7244691399/10000000000) (1817172993/2500000000) (imul_nn (7256686171/10000000000) (18141743/25000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-2998693/2500000000) (2998693/2500000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6867770913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3446541407/5000000000) := sin_encl2 _ (777/1024) (iadd (6867770913/10000000000) (3446541407/5000000000) (imul_nn (1376084327/2000000000) (1720108023/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_px (-6325361/5000000000) (6325361/5000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2506499463/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2528459307/5000000000) := imul_nn (2506499463/5000000000) (2528459307/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (475218699/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1198900673/2500000000) := imul_nn (475218699/1000000000) (1198900673/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7506499463/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7528459307/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (475218699/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1198900673/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp65 rp66 h1 h2
  have hx3 : (19659/16384) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (19749/16384) := imul_nn (19659/16384) (19749/16384) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2463/2048) (45/16384) (by norm_num) hx3
  have hc3 : (3573350781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3624615099/10000000000) := cos_encl2 _ (2463/2048) (isub (3573350781/10000000000) (3624615099/10000000000) (imul_nn (449872019/1250000000) (112468429/312500000) pt46.1 hd3.1 (by norm_num)) (imul_px (-25625371/10000000000) (25625371/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9319992691/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4669898863/5000000000) := sin_encl2 _ (2463/2048) (iadd (9319992691/10000000000) (4669898863/5000000000) (imul_nn (2332469403/2500000000) (1865982561/2000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-9884921/10000000000) (9884921/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1993447843/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1019738637/5000000000) := imul_nn (1993447843/10000000000) (1019738637/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5199299053/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1051052577/2000000000) := imul_nn (5199299053/10000000000) (1051052577/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (17006446769/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1068524743/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9951486043/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10050865577/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4 : (1587641/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1594951/1048576) := imul_nn (1587641/1048576) (1594951/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (777/512) (3655/1048576) (by norm_num) hx4
  have hc4 : (497120167/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (70842287/1250000000) := cos_encl2 _ (777/512) (isub (497120167/10000000000) (70842287/1250000000) (imul_nn (106385523/2000000000) (16622839/312500000) pt47.1 hd4.1 (by norm_num)) (imul_px (-4350931/1250000000) (4350931/1250000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983927651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993848299/5000000000) := sin_encl2 _ (777/512) (iadd (9983927651/10000000000) (4993848299/5000000000) (imul_nn (312055681/312500000) (9985842457/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-1854141/10000000000) (1854141/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (59505469/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (34288771/1250000000) := imul_nn (59505469/2500000000) (34288771/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (74692491/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2417100401/5000000000) := imul_nn (74692491/156250000) (2417100401/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3448893729/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2171338257/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14731805467/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14885066379/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5 : (1843195/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1851397/1048576) := imul_nn (1843195/1048576) (1851397/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (451/256) (4101/1048576) (by norm_num) hx5
  have hc5 : (-1936045917/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232404041/1250000000) := cos_encl2 _ (451/256) (isub (-1936045917/10000000000) (-232404041/1250000000) (imul_py (-94882319/500000000) (-379526373/2000000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-38399537/10000000000) (38399537/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4905399637/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4912858913/5000000000) := sin_encl2 _ (451/256) (iadd (4905399637/5000000000) (4912858913/5000000000) (imul_nn (2454555251/2500000000) (306821753/312500000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-742173/1000000000) (742173/1000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-208443667/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-395344479/5000000000) := imul_px (-208443667/2500000000) (-395344479/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (10430771/25000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (423152909/1000000000) := imul_nn (10430771/25000000) (423152909/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (16410693977/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8290008549/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18904113867/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19116595469/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6 : (2051579/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2060805/1048576) := imul_nn (2051579/1048576) (2060805/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (251/128) (4613/1048576) (by norm_num) hx6
  have hc6 : (-1921938499/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3762465873/10000000000) := cos_encl2 _ (251/128) (isub (-1921938499/5000000000) (-3762465873/10000000000) (imul_py (-1901594919/5000000000) (-3803153033/10000000000) pt49.1 hd6.1 (by norm_num)) (imul_px (-1017179/250000000) (1017179/250000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (576983307/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1853057031/2000000000) := sin_encl2 _ (251/128) (iadd (576983307/625000000) (1853057031/2000000000) (imul_nn (2312116071/2500000000) (9248553783/10000000000) pt49.2 hd6.1 (by norm_num)) (imul_nx (-4182843/2500000000) (4182843/2500000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-752360673/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-58095107/400000000) := imul_px (-752360673/5000000000) (-58095107/400000000) hp6 hc6 (by norm_num)
  have hi6 : (3563610471/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1813490957/5000000000) := imul_nn (3563610471/10000000000) (1813490957/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (14905972631/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15127639423/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11233862169/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22743577383/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7 : (2228537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2238151/1048576) := imul_nn (2228537/1048576) (2238151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2181/1024) (4807/1048576) (by norm_num) hx7
  have hc7 : (-5342983019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-263260059/500000000) := cos_encl2 _ (2181/1024) (isub (-5342983019/10000000000) (-263260059/500000000) (imul_py (-165753749/312500000) (-5304064231/10000000000) pt50.1 hd7.1 (by norm_num)) (imul_px (-38863051/10000000000) (38863051/10000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8452995211/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8501715781/10000000000) := sin_encl2 _ (2181/1024) (iadd (8452995211/10000000000) (8501715781/10000000000) (imul_nn (1695462191/2000000000) (8477400037/10000000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-759867/312500000) (759867/312500000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1929425149/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-93632459/500000000) := imul_px (-1929425149/10000000000) (-93632459/500000000) hp7 hc7 (by norm_num)
  have hi7 : (1503218397/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1535043643/5000000000) := imul_nn (1503218397/5000000000) (1535043643/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6488273741/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13254990243/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6368540283/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25813664669/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8 : (595295/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (597921/262144) := imul_nn (595295/262144) (597921/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4661/2048) (1313/262144) (by norm_num) hx8
  have hc8 : (-6519111347/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6442741773/10000000000) := cos_encl2 _ (4661/2048) (isub (-6519111347/10000000000) (-6442741773/10000000000) (imul_py (-810120901/1250000000) (-810110739/1250000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-38144139/10000000000) (38144139/10000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (14810593/19531250) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3824020777/5000000000) := sin_encl2 _ (4661/2048) (iadd (14810593/19531250) (3824020777/5000000000) (imul_nn (7615484821/10000000000) (7615580349/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_nx (-6492241/2000000000) (6492241/2000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-137201057/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1067269233/5000000000) := imul_px (-137201057/625000000) (-1067269233/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1256162063/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2575367909/10000000000) := imul_nn (1256162063/5000000000) (2575367909/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1078133057/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11120451777/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13993242629/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14194516289/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9 : (2516047/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2527153/1048576) := imul_nn (2516047/1048576) (2527153/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4925/2048) (5553/1048576) (by norm_num) hx9
  have hc9 : (-1860439543/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7370487129/10000000000) := cos_encl2 _ (4925/2048) (isub (-1860439543/2500000000) (-7370487129/10000000000) (imul_py (-3703087289/5000000000) (-7406070723/10000000000) pt52.1 hd9.1 (by norm_num)) (imul_px (-17791797/5000000000) (17791797/5000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (667995367/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3379245221/5000000000) := sin_encl2 _ (4925/2048) (iadd (667995367/1000000000) (3379245221/5000000000) (imul_nn (1343834989/2000000000) (6719269167/10000000000) pt52.2 hd9.1 (by norm_num)) (imul_nx (-1568851/400000000) (1568851/400000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-235607679/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2293795047/10000000000) := imul_px (-235607679/1000000000) (-2293795047/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2078891717/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (267469093/1250000000) := imul_nn (2078891717/10000000000) (267469093/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (421262689/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (882665673/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1202615079/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15264392661/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10 : (1318265/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1324167/524288) := imul_nn (1318265/524288) (1324167/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5161/2048) (2951/524288) (by norm_num) hx10
  have hc10 : (-8162410193/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-202418231/250000000) := cos_encl2 _ (5161/2048) (isub (-8162410193/10000000000) (-202418231/250000000) (imul_py (-4064817053/5000000000) (-8129505327/10000000000) pt53.1 hd10.1 (by norm_num)) (imul_px (-32776087/10000000000) (32776087/10000000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (722162141/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5868906059/10000000000) := sin_encl2 _ (5161/2048) (iadd (722162141/1250000000) (5868906059/10000000000) (imul_nn (363940967/625000000) (1164629543/2000000000) pt53.2 hd10.1 (by norm_num)) (imul_nx (-5719793/1250000000) (5719793/1250000000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1222787937/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-476529019/2000000000) := imul_px (-1222787937/5000000000) (-476529019/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1700099911/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1758408941/10000000000) := imul_nn (1700099911/10000000000) (1758408941/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2989838953/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1288802327/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15882738443/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32287194263/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11 : (686511/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (689489/262144) := imul_nn (686511/262144) (689489/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5375/2048) (1489/262144) (by norm_num) hx11
  have hc11 : (-8720738261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2166109907/2500000000) := cos_encl2 _ (5375/2048) (isub (-8720738261/10000000000) (-2166109907/2500000000) (imul_py (-8692659059/10000000000) (-869251883/1000000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-14039601/5000000000) (14039601/5000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2446996627/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2496411537/5000000000) := sin_encl2 _ (5375/2048) (iadd (2446996627/5000000000) (2496411537/5000000000) (imul_nn (494336829/1000000000) (2471724019/5000000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-12343759/2500000000) (12343759/2500000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2485704319/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1211910043/5000000000) := imul_px (-2485704319/10000000000) (-1211910043/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1369062473/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1423122849/10000000000) := imul_nn (1369062473/10000000000) (1423122849/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3493973587/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4020191549/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33134539359/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4213789639/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12 : (2845647/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2858033/1048576) := imul_nn (2845647/1048576) (2858033/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2785/1024) (6193/1048576) (by norm_num) hx12
  have hc12 : (-4573723841/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9098921853/10000000000) := cos_encl2 _ (2785/1024) (isub (-4573723841/5000000000) (-9098921853/10000000000) (imul_py (-1140408041/1250000000) (-9123105207/10000000000) pt55.1 hd12.1 (by norm_num)) (imul_px (-12091677/5000000000) (12091677/5000000000) pt55.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4040682119/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4148519451/10000000000) := sin_encl2 _ (2785/1024) (iadd (4040682119/10000000000) (4148519451/10000000000) (imul_nn (4094565077/10000000000) (4094636493/10000000000) pt55.2 hd12.1 (by norm_num)) (imul_nx (-26941479/5000000000) (26941479/5000000000) pt55.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1245621853/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-486076511/2000000000) := imul_px (-1245621853/5000000000) (-486076511/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (1079293073/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1129820397/10000000000) := imul_nn (1079293073/10000000000) (1129820397/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1002729881/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (794904497/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2138364527/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34840137509/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-757643349/10000000000) (-470029631/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (37367920109/10000000000) (38215275831/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3736865559/1250000000) (-1458229533/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (209854759/312500000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (429032777/500000000) := iadd (209854759/312500000) (429032777/500000000) (iadd (915256919/250000000) (188726231/50000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1095169041/10000000000) (1743821741/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-2075437879/1250000000) (-250589593/156250000) hM hI12 (by norm_num)
  have f3 := icmul (3237879219/2500000000) (3389461191/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3575058229/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5395807897/10000000000) := isub (3575058229/10000000000) (5395807897/10000000000) (isub (17132902993/10000000000) (18347324773/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (209854759/312500000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3575058229/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (67/128) (17/32) (351/320) (2284579/8388608) (209854759/312500000) (3575058229/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (87/80) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (699/640) with g2 | g2
    · 
      exact bx0 σ t h1 g1 h3 g2
    · 
      exact bx1 σ t h1 g1 g2 h4
  · 
    rcases le_total t (699/640) with g3 | g3
    · 
      exact bx2 σ t g1 h2 h3 g3
    · 
      exact bx3 σ t g1 h2 g3 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (87/80) ≤ |s.im| → |s.im| ≤ (351/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c48
end EM

#print axioms EM.RB_T120_c48.zeta_ne_zero_rect
