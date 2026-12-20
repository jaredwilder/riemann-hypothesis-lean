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

namespace RB_T120_c50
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

theorem logb19 : (2944438979165499/1000000000000000) ≤ Real.log (((19:ℕ)):ℝ) ∧ Real.log (((19:ℕ)):ℝ) ≤ (368054872395917/125000000000000) :=
  log_next 18 (by norm_num) 40 (361296469736903/125000000000000) (144518587894853/50000000000000) (2944438979165499/1000000000000000) (368054872395917/125000000000000) logb18.1 logb18.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb20 : (2995732273553049/1000000000000000) ≤ Real.log (((20:ℕ)):ℝ) ∧ Real.log (((20:ℕ)):ℝ) ≤ (2995732273554887/1000000000000000) :=
  log_next 19 (by norm_num) 40 (2944438979165499/1000000000000000) (368054872395917/125000000000000) (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) logb19.1 logb19.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb21 : (3044522437722481/1000000000000000) ≤ Real.log (((21:ℕ)):ℝ) ∧ Real.log (((21:ℕ)):ℝ) ≤ (19028265235777/6250000000000) :=
  log_next 20 (by norm_num) 40 (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) (3044522437722481/1000000000000000) (19028265235777/6250000000000) logb20.1 logb20.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb22 : (3091042453357373/1000000000000000) ≤ Real.log (((22:ℕ)):ℝ) ∧ Real.log (((22:ℕ)):ℝ) ≤ (3091042453359213/1000000000000000) :=
  log_next 21 (by norm_num) 40 (3044522437722481/1000000000000000) (19028265235777/6250000000000) (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) logb21.1 logb21.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb23 : (1567747107964103/500000000000000) ≤ Real.log (((23:ℕ)):ℝ) ∧ Real.log (((23:ℕ)):ℝ) ≤ (3135494215930047/1000000000000000) :=
  log_next 22 (by norm_num) 40 (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) (1567747107964103/500000000000000) (3135494215930047/1000000000000000) logb22.1 logb22.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb24 : (3178053830347001/1000000000000000) ≤ Real.log (((24:ℕ)):ℝ) ∧ Real.log (((24:ℕ)):ℝ) ≤ (3178053830348843/1000000000000000) :=
  log_next 23 (by norm_num) 40 (1567747107964103/500000000000000) (3135494215930047/1000000000000000) (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) logb23.1 logb23.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb25 : (402359478108407/125000000000000) ≤ Real.log (((25:ℕ)):ℝ) ∧ Real.log (((25:ℕ)):ℝ) ≤ (3218875824869099/1000000000000000) :=
  log_next 24 (by norm_num) 40 (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) (402359478108407/125000000000000) (3218875824869099/1000000000000000) logb24.1 logb24.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb26 : (3258096538020537/1000000000000000) ≤ Real.log (((26:ℕ)):ℝ) ∧ Real.log (((26:ℕ)):ℝ) ≤ (3258096538022381/1000000000000000) :=
  log_next 25 (by norm_num) 40 (402359478108407/125000000000000) (3218875824869099/1000000000000000) (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) logb25.1 logb25.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb27 : (411979608250423/125000000000000) ≤ Real.log (((27:ℕ)):ℝ) ∧ Real.log (((27:ℕ)):ℝ) ≤ (3295836866005229/1000000000000000) :=
  log_next 26 (by norm_num) 40 (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) (411979608250423/125000000000000) (3295836866005229/1000000000000000) logb26.1 logb26.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb28 : (1666102255087129/500000000000000) ≤ Real.log (((28:ℕ)):ℝ) ∧ Real.log (((28:ℕ)):ℝ) ≤ (416525563772013/125000000000000) :=
  log_next 27 (by norm_num) 40 (411979608250423/125000000000000) (3295836866005229/1000000000000000) (1666102255087129/500000000000000) (416525563772013/125000000000000) logb27.1 logb27.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb29 : (420911978748191/125000000000000) ≤ Real.log (((29:ℕ)):ℝ) ∧ Real.log (((29:ℕ)):ℝ) ≤ (26938366639899/8000000000000) :=
  log_next 28 (by norm_num) 40 (1666102255087129/500000000000000) (416525563772013/125000000000000) (420911978748191/125000000000000) (26938366639899/8000000000000) logb28.1 logb28.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb30 : (3401197381661209/1000000000000000) ≤ Real.log (((30:ℕ)):ℝ) ∧ Real.log (((30:ℕ)):ℝ) ≤ (3401197381663057/1000000000000000) :=
  log_next 29 (by norm_num) 40 (420911978748191/125000000000000) (26938366639899/8000000000000) (3401197381661209/1000000000000000) (3401197381663057/1000000000000000) logb29.1 logb29.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb31 : (3433987204484199/1000000000000000) ≤ Real.log (((31:ℕ)):ℝ) ∧ Real.log (((31:ℕ)):ℝ) ≤ (107312100140189/31250000000000) :=
  log_next 30 (by norm_num) 40 (3401197381661209/1000000000000000) (3401197381663057/1000000000000000) (3433987204484199/1000000000000000) (107312100140189/31250000000000) logb30.1 logb30.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb32 : (3465735902798779/1000000000000000) ≤ Real.log (((32:ℕ)):ℝ) ∧ Real.log (((32:ℕ)):ℝ) ≤ (3465735902800629/1000000000000000) :=
  log_next 31 (by norm_num) 40 (3433987204484199/1000000000000000) (107312100140189/31250000000000) (3465735902798779/1000000000000000) (3465735902800629/1000000000000000) logb31.1 logb31.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb33 : (874126890366383/250000000000000) ≤ Real.log (((33:ℕ)):ℝ) ∧ Real.log (((33:ℕ)):ℝ) ≤ (3496507561467383/1000000000000000) :=
  log_next 32 (by norm_num) 40 (3465735902798779/1000000000000000) (3465735902800629/1000000000000000) (874126890366383/250000000000000) (3496507561467383/1000000000000000) logb32.1 logb32.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb34 : (3526360524615213/1000000000000000) ≤ Real.log (((34:ℕ)):ℝ) ∧ Real.log (((34:ℕ)):ℝ) ≤ (705272104923413/200000000000000) :=
  log_next 33 (by norm_num) 40 (874126890366383/250000000000000) (3496507561467383/1000000000000000) (3526360524615213/1000000000000000) (705272104923413/200000000000000) logb33.1 logb33.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb35 : (711069612297693/200000000000000) ≤ Real.log (((35:ℕ)):ℝ) ∧ Real.log (((35:ℕ)):ℝ) ≤ (1777674030745159/500000000000000) :=
  log_next 34 (by norm_num) 40 (3526360524615213/1000000000000000) (705272104923413/200000000000000) (711069612297693/200000000000000) (1777674030745159/500000000000000) logb34.1 logb34.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb36 : (3583518938455161/1000000000000000) ≤ Real.log (((36:ℕ)):ℝ) ∧ Real.log (((36:ℕ)):ℝ) ≤ (716703787691403/200000000000000) :=
  log_next 35 (by norm_num) 40 (711069612297693/200000000000000) (1777674030745159/500000000000000) (3583518938455161/1000000000000000) (716703787691403/200000000000000) logb35.1 logb35.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb37 : (144436716505731/40000000000000) ≤ Real.log (((37:ℕ)):ℝ) ∧ Real.log (((37:ℕ)):ℝ) ≤ (361091791264513/100000000000000) :=
  log_next 36 (by norm_num) 40 (3583518938455161/1000000000000000) (716703787691403/200000000000000) (144436716505731/40000000000000) (361091791264513/100000000000000) logb36.1 logb36.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((7189160523/10000000000) ≤ Real.cos (787/1024) ∧ Real.cos (787/1024) ≤ (1797290131/2500000000)) ∧ ((3475484533/5000000000) ≤ Real.sin (787/1024) ∧ Real.sin (787/1024) ≤ (6950969067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3457358561/10000000000) ≤ Real.cos (1247/1024) ∧ Real.cos (1247/1024) ≤ (1728679281/5000000000)) ∧ ((9383318803/10000000000) ≤ Real.sin (1247/1024) ∧ Real.sin (1247/1024) ≤ (2345829701/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((341685809/10000000000) ≤ Real.cos (3147/2048) ∧ Real.cos (3147/2048) ≤ (34168581/1000000000)) ∧ ((1998832167/2000000000) ≤ Real.sin (3147/2048) ∧ Real.sin (3147/2048) ≤ (2498540209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1058838659/5000000000) ≤ Real.cos (1827/1024) ∧ Real.cos (1827/1024) ≤ (-2117677317/10000000000)) ∧ ((1221650029/1250000000) ≤ Real.sin (1827/1024) ∧ Real.sin (1827/1024) ≤ (9773200233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2018382653/5000000000) ≤ Real.cos (1017/512) ∧ Real.cos (1017/512) ≤ (-807353061/2000000000)) ∧ ((4574508877/5000000000) ≤ Real.sin (1017/512) ∧ Real.sin (1017/512) ≤ (1829803551/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-276695611/500000000) ≤ Real.cos (2209/1024) ∧ Real.cos (2209/1024) ≤ (-5533912219/10000000000)) ∧ ((8329214581/10000000000) ≤ Real.sin (2209/1024) ∧ Real.sin (2209/1024) ≤ (4164607291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1675316717/2500000000) ≤ Real.cos (4721/2048) ∧ Real.cos (4721/2048) ≤ (-6701266867/10000000000)) ∧ ((1855616851/2500000000) ≤ Real.sin (4721/2048) ∧ Real.sin (4721/2048) ≤ (1484493481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7612501563/10000000000) ≤ Real.cos (4989/2048) ∧ Real.cos (4989/2048) ≤ (-3806250781/5000000000)) ∧ ((1621145813/2500000000) ≤ Real.sin (4989/2048) ∧ Real.sin (4989/2048) ≤ (6484583253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8315753467/10000000000) ≤ Real.cos (1307/512) ∧ Real.cos (1307/512) ≤ (-4157876733/5000000000)) ∧ ((5554119577/10000000000) ≤ Real.sin (1307/512) ∧ Real.sin (1307/512) ≤ (2777059789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1106780771/1250000000) ≤ Real.cos (1361/512) ∧ Real.cos (1361/512) ≤ (-8854246167/10000000000)) ∧ ((4647830117/10000000000) ≤ Real.sin (1361/512) ∧ Real.sin (1361/512) ≤ (2323915059/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4630774659/5000000000) ≤ Real.cos (2821/1024) ∧ Real.cos (2821/1024) ≤ (-9261549317/10000000000)) ∧ ((75428653/200000000) ≤ Real.sin (2821/1024) ∧ Real.sin (2821/1024) ≤ (3771432651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1194785501/1250000000) ≤ Real.cos (5823/2048) ∧ Real.cos (5823/2048) ≤ (-9558284007/10000000000)) ∧ ((2939252769/10000000000) ≤ Real.sin (5823/2048) ∧ Real.sin (5823/2048) ≤ (293925277/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4884014809/5000000000) ≤ Real.cos (749/256) ∧ Real.cos (749/256) ≤ (-9768029617/10000000000)) ∧ ((2141400801/10000000000) ≤ Real.sin (749/256) ∧ Real.sin (749/256) ≤ (1070700401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-2475665583/2500000000) ≤ Real.cos (1537/512) ∧ Real.cos (1537/512) ≤ (-9902662331/10000000000)) ∧ ((139186161/1000000000) ≤ Real.sin (1537/512) ∧ Real.sin (1537/512) ≤ (1391861611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-1995396491/2000000000) ≤ Real.cos (6295/2048) ∧ Real.cos (6295/2048) ≤ (-4988491227/5000000000)) ∧ ((339050547/5000000000) ≤ Real.sin (6295/2048) ∧ Real.sin (6295/2048) ≤ (135620219/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2499999713/2500000000) ≤ Real.cos (6433/2048) ∧ Real.cos (6433/2048) ≤ (-9999998851/10000000000)) ∧ ((4793723/10000000000) ≤ Real.sin (6433/2048) ∧ Real.sin (6433/2048) ≤ (1198431/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9980469543/10000000000) ≤ Real.cos (3281/1024) ∧ Real.cos (3281/1024) ≤ (-4990234771/5000000000)) ∧ ((-312341047/5000000000) ≤ Real.sin (3281/1024) ∧ Real.sin (3281/1024) ≤ (-624682093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-396999201/400000000) ≤ Real.cos (6685/2048) ∧ Real.cos (6685/2048) ≤ (-1240622503/1250000000)) ∧ ((-152826061/1250000000) ≤ Real.sin (6685/2048) ∧ Real.sin (6685/2048) ≤ (-1222608487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9838979993/10000000000) ≤ Real.cos (3401/1024) ∧ Real.cos (3401/1024) ≤ (-1229872499/1250000000)) ∧ ((-1787308791/10000000000) ≤ Real.sin (3401/1024) ∧ Real.sin (3401/1024) ≤ (-178730879/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-239903801/250000000) ≤ Real.cos (3509/1024) ∧ Real.cos (3509/1024) ≤ (-9596152039/10000000000)) ∧ ((-1406579721/5000000000) ≤ Real.sin (3509/1024) ∧ Real.sin (3509/1024) ≤ (-2813159441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4722903141/5000000000) ≤ Real.cos (7119/2048) ∧ Real.cos (7119/2048) ≤ (-9445806281/10000000000)) ∧ ((-1641397553/5000000000) ≤ Real.sin (7119/2048) ∧ Real.sin (7119/2048) ≤ (-656559021/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-1856321207/2000000000) ≤ Real.cos (7215/2048) ∧ Real.cos (7215/2048) ≤ (-4640803017/5000000000)) ∧ ((-3721799219/10000000000) ≤ Real.sin (7215/2048) ∧ Real.sin (7215/2048) ≤ (-1860899609/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-2275772139/2500000000) ≤ Real.cos (1827/512) ∧ Real.cos (1827/512) ≤ (-1820617711/2000000000)) ∧ ((-4139296891/10000000000) ≤ Real.sin (1827/512) ∧ Real.sin (1827/512) ≤ (-413929689/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-4457334657/5000000000) ≤ Real.cos (7397/2048) ∧ Real.cos (7397/2048) ≤ (-8914669313/10000000000)) ∧ ((-4530857649/10000000000) ≤ Real.sin (7397/2048) ∧ Real.sin (7397/2048) ≤ (-283178603/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-8716605943/10000000000) ≤ Real.cos (7483/2048) ∧ Real.cos (7483/2048) ≤ (-4358302971/5000000000)) ∧ ((-1225274991/2500000000) ≤ Real.sin (7483/2048) ∧ Real.sin (7483/2048) ≤ (-4901099963/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1702687389/2000000000) ≤ Real.cos (7565/2048) ∧ Real.cos (7565/2048) ≤ (-532089809/625000000)) ∧ ((-1049216687/2000000000) ≤ Real.sin (7565/2048) ∧ Real.sin (7565/2048) ≤ (-2623041717/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-8302069511/10000000000) ≤ Real.cos (7645/2048) ∧ Real.cos (7645/2048) ≤ (-830206951/1000000000)) ∧ ((-5574553063/10000000000) ≤ Real.sin (7645/2048) ∧ Real.sin (7645/2048) ≤ (-2787276531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-2021665403/2500000000) ≤ Real.cos (3861/1024) ∧ Real.cos (3861/1024) ≤ (-8086661611/10000000000)) ∧ ((-58826783/100000000) ≤ Real.sin (3861/1024) ∧ Real.sin (3861/1024) ≤ (-5882678299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-1966464431/2500000000) ≤ Real.cos (7797/2048) ∧ Real.cos (7797/2048) ≤ (-7865857723/10000000000)) ∧ ((-6174810303/10000000000) ≤ Real.sin (7797/2048) ∧ Real.sin (7797/2048) ≤ (-3087405151/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((7168765533/10000000000) ≤ Real.cos (395/512) ∧ Real.cos (395/512) ≤ (3584382767/5000000000)) ∧ ((6972001199/10000000000) ≤ Real.sin (395/512) ∧ Real.sin (395/512) ≤ (17430003/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((3406910249/10000000000) ≤ Real.cos (2505/2048) ∧ Real.cos (2505/2048) ≤ (13627641/40000000)) ∧ ((9401753163/10000000000) ≤ Real.sin (2505/2048) ∧ Real.sin (2505/2048) ≤ (2350438291/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((273358899/10000000000) ≤ Real.cos (3161/2048) ∧ Real.cos (3161/2048) ≤ (2733589/100000000)) ∧ ((9996263047/10000000000) ≤ Real.sin (3161/2048) ∧ Real.sin (3161/2048) ≤ (1249532881/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-1096982521/5000000000) ≤ Real.cos (1835/1024) ∧ Real.cos (1835/1024) ≤ (-2193965041/10000000000)) ∧ ((9756357793/10000000000) ≤ Real.sin (1835/1024) ∧ Real.sin (1835/1024) ≤ (4878178897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-4112569357/10000000000) ≤ Real.cos (4085/2048) ∧ Real.cos (4085/2048) ≤ (-1028142339/2500000000)) ∧ ((9115194637/10000000000) ≤ Real.sin (4085/2048) ∧ Real.sin (4085/2048) ≤ (4557597319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-112218919/200000000) ≤ Real.cos (4437/2048) ∧ Real.cos (4437/2048) ≤ (-5610945949/10000000000)) ∧ ((827751687/1000000000) ≤ Real.sin (4437/2048) ∧ Real.sin (4437/2048) ≤ (8277516871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-6773431211/10000000000) ≤ Real.cos (4741/2048) ∧ Real.cos (4741/2048) ≤ (-677343121/1000000000)) ∧ ((7356672457/10000000000) ≤ Real.sin (4741/2048) ∧ Real.sin (4741/2048) ≤ (3678336229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-7678592511/10000000000) ≤ Real.cos (2505/1024) ∧ Real.cos (2505/1024) ≤ (-767859251/1000000000)) ∧ ((3203092921/5000000000) ≤ Real.sin (2505/1024) ∧ Real.sin (2505/1024) ≤ (6406185843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-4187467961/5000000000) ≤ Real.cos (2625/1024) ∧ Real.cos (2625/1024) ≤ (-8374935921/10000000000)) ∧ ((5464471457/10000000000) ≤ Real.sin (2625/1024) ∧ Real.sin (2625/1024) ≤ (2732235729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-1113235503/1250000000) ≤ Real.cos (5467/2048) ∧ Real.cos (5467/2048) ≤ (-8905884023/10000000000)) ∧ ((181924071/400000000) ≤ Real.sin (5467/2048) ∧ Real.sin (5467/2048) ≤ (284256361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-186102177/200000000) ≤ Real.cos (2833/1024) ∧ Real.cos (2833/1024) ≤ (-9305108849/10000000000)) ∧ ((457830299/1250000000) ≤ Real.sin (2833/1024) ∧ Real.sin (2833/1024) ≤ (3662642393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-299795329/312500000) ≤ Real.cos (731/256) ∧ Real.cos (731/256) ≤ (-9593450527/10000000000)) ∧ ((1411179203/5000000000) ≤ Real.sin (731/256) ∧ Real.sin (731/256) ≤ (2822358407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-9793441349/10000000000) ≤ Real.cos (6017/2048) ∧ Real.cos (6017/2048) ≤ (-2448360337/2500000000)) ∧ ((80880223/400000000) ≤ Real.sin (6017/2048) ∧ Real.sin (6017/2048) ≤ (252750697/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-1239941747/1250000000) ≤ Real.cos (3087/1024) ∧ Real.cos (3087/1024) ≤ (-396781359/400000000)) ∧ ((158254429/1250000000) ≤ Real.sin (3087/1024) ∧ Real.sin (3087/1024) ≤ (1266035433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-9985054983/10000000000) ≤ Real.cos (3161/1024) ∧ Real.cos (3161/1024) ≤ (-4992527491/5000000000)) ∧ ((136628373/2500000000) ≤ Real.sin (3161/1024) ∧ Real.sin (3161/1024) ≤ (546513493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-399967721/400000000) ≤ Real.cos (1615/512) ∧ Real.cos (1615/512) ≤ (-156237391/156250000)) ∧ ((-127038797/10000000000) ≤ Real.sin (1615/512) ∧ Real.sin (1615/512) ≤ (-31759699/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-1246374559/1250000000) ≤ Real.cos (3295/1024) ∧ Real.cos (3295/1024) ≤ (-9970996471/10000000000)) ∧ ((-761071193/10000000000) ≤ Real.sin (3295/1024) ∧ Real.sin (3295/1024) ≤ (-95133899/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-495366881/500000000) ≤ Real.cos (6713/2048) ∧ Real.cos (6713/2048) ≤ (-9907337619/10000000000)) ∧ ((-1358183083/10000000000) ≤ Real.sin (6713/2048) ∧ Real.sin (6713/2048) ≤ (-679091541/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-4906812677/5000000000) ≤ Real.cos (3415/1024) ∧ Real.cos (3415/1024) ≤ (-9813625353/10000000000)) ∧ ((-384330973/2000000000) ≤ Real.sin (3415/1024) ∧ Real.sin (3415/1024) ≤ (-120103429/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-969391597/1000000000) ≤ Real.cos (3471/1024) ∧ Real.cos (3471/1024) ≤ (-9693915969/10000000000)) ∧ ((-1227598589/5000000000) ≤ Real.sin (3471/1024) ∧ Real.sin (3471/1024) ≤ (-2455197177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-4776957793/5000000000) ≤ Real.cos (881/256) ∧ Real.cos (881/256) ≤ (-1910783117/2000000000)) ∧ ((-1476710617/5000000000) ≤ Real.sin (881/256) ∧ Real.sin (881/256) ≤ (-2953421233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-375868271/400000000) ≤ Real.cos (7149/2048) ∧ Real.cos (7149/2048) ≤ (-4698353387/5000000000)) ∧ ((-3420804261/10000000000) ≤ Real.sin (7149/2048) ∧ Real.sin (7149/2048) ≤ (-171040213/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-9224209077/10000000000) ≤ Real.cos (3623/1024) ∧ Real.cos (3623/1024) ≤ (-2306052269/2500000000)) ∧ ((-482732569/1250000000) ≤ Real.sin (3623/1024) ∧ Real.sin (3623/1024) ≤ (-3861860551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-1807878549/2000000000) ≤ Real.cos (7339/2048) ∧ Real.cos (7339/2048) ≤ (-1129924093/1250000000)) ∧ ((-4276608331/10000000000) ≤ Real.sin (7339/2048) ∧ Real.sin (7339/2048) ≤ (-427660833/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-8845068369/10000000000) ≤ Real.cos (1857/512) ∧ Real.cos (1857/512) ≤ (-552816773/625000000)) ∧ ((-1166318073/2500000000) ≤ Real.sin (1857/512) ∧ Real.sin (1857/512) ≤ (-4665272291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-8430431009/10000000000) ≤ Real.cos (7597/2048) ∧ Real.cos (7597/2048) ≤ (-263450969/312500000)) ∧ ((-84038439/156250000) ≤ Real.sin (7597/2048) ∧ Real.sin (7597/2048) ≤ (-1075692019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-64171541/78125000) ≤ Real.cos (7677/2048) ∧ Real.cos (7677/2048) ≤ (-8213957247/10000000000)) ∧ ((-1425896787/2500000000) ≤ Real.sin (7677/2048) ∧ Real.sin (7677/2048) ≤ (-5703587147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-1598165337/2000000000) ≤ Real.cos (7755/2048) ∧ Real.cos (7755/2048) ≤ (-1997706671/2500000000)) ∧ ((-93940807/156250000) ≤ Real.sin (7755/2048) ∧ Real.sin (7755/2048) ≤ (-6012211647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-7768420071/10000000000) ≤ Real.cos (7829/2048) ∧ Real.cos (7829/2048) ≤ (-776842007/1000000000)) ∧ ((-6296955583/10000000000) ≤ Real.sin (7829/2048) ∧ Real.sin (7829/2048) ≤ (-3148477791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-3769540537/5000000000) ≤ Real.cos (3951/1024) ∧ Real.cos (3951/1024) ≤ (-7539081073/10000000000)) ∧ ((-6569798823/10000000000) ≤ Real.sin (3951/1024) ∧ Real.sin (3951/1024) ≤ (-3284899411/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-3655083891/5000000000) ≤ Real.cos (1993/512) ∧ Real.cos (1993/512) ≤ (-7310167781/10000000000)) ∧ ((-3411797437/5000000000) ≤ Real.sin (1993/512) ∧ Real.sin (1993/512) ≤ (-6823594873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-442475973/625000000) ≤ Real.cos (1005/256) ∧ Real.cos (1005/256) ≤ (-7079615567/10000000000)) ∧ ((-441406857/625000000) ≤ Real.sin (1005/256) ∧ Real.sin (1005/256) ≤ (-7062509711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-6848378597/10000000000) ≤ Real.cos (4053/1024) ∧ Real.cos (4053/1024) ≤ (-1712094649/2500000000)) ∧ ((-910869353/1250000000) ≤ Real.sin (4053/1024) ∧ Real.sin (4053/1024) ≤ (-7286954823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-3308677329/5000000000) ≤ Real.cos (4085/1024) ∧ Real.cos (4085/1024) ≤ (-6617354657/10000000000)) ∧ ((-749737403/1000000000) ≤ Real.sin (4085/1024) ∧ Real.sin (4085/1024) ≤ (-7497374029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-6383628219/10000000000) ≤ Real.cos (8233/2048) ∧ Real.cos (8233/2048) ≤ (-3191814109/5000000000)) ∧ ((-769735609/1000000000) ≤ Real.sin (8233/2048) ∧ Real.sin (8233/2048) ≤ (-7697356089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (129/256) 129 256 (679881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((37:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (172385/1048576) :=
  rpow_hi 37 (by norm_num) (1/2) 128 256 (172385/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (177/160) ≤ t) (h4 : t ≤ (711/640)) : ZC σ t := by
  refine ⟨31, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (711/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (804041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (807735/1048576) := imul_nn (804041/1048576) (807735/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (787/1024) (1847/1048576) (by norm_num) hx2
  have hc2 : (7176905679/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1440280843/2000000000) := cos_encl2 _ (787/1024) (isub (7176905679/10000000000) (1440280843/2000000000) (imul_nn (718914937/1000000000) (1797290131/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12243691/10000000000) (12243691/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (867286879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6963632317/10000000000) := sin_encl2 _ (787/1024) (iadd (867286879/1250000000) (6963632317/10000000000) (imul_nn (3475479141/5000000000) (6950969067/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-50653/40000000) (50653/40000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5061115503/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1273040739/2500000000) := imul_nn (5061115503/10000000000) (1273040739/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4892848551/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2462016397/5000000000) := imul_nn (4892848551/10000000000) (2462016397/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15061115503/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3773040739/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4892848551/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2462016397/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1274079/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1279777/1048576) := imul_nn (1274079/1048576) (1279777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1247/1024) (2849/1048576) (by norm_num) hx3
  have hc3 : (3431851151/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (348285321/1000000000) := cos_encl2 _ (1247/1024) (isub (3431851151/10000000000) (348285321/1000000000) (imul_nn (3457345799/10000000000) (1728679281/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3186831/1250000000) (3186831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4686945231/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (939271251/1000000000) := sin_encl2 _ (1247/1024) (iadd (4686945231/5000000000) (939271251/1000000000) (imul_nn (1172910521/1250000000) (2345829701/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4696853/5000000000) (4696853/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (197289483/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1005413413/5000000000) := imul_nn (197289483/1000000000) (1005413413/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5388840953/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5422886679/10000000000) := imul_nn (5388840953/10000000000) (5422886679/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17034010333/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8551494891/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (321302797/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10346919473/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (803815/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (807449/524288) := imul_nn (803815/524288) (807449/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3147/2048) (1817/524288) (by norm_num) hx4
  have hc4 : (76761867/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376322099/10000000000) := cos_encl2 _ (3147/2048) (isub (76761867/2500000000) (376322099/10000000000) (imul_nn (341683757/10000000000) (34168581/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34636289/10000000000) (34636289/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9992916651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9995345001/10000000000) := sin_encl2 _ (3147/2048) (iadd (9992916651/10000000000) (9995345001/10000000000) (imul_nn (624631301/625000000) (2498540209/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-236833/2000000000) (236833/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (19086821/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (37632219/2000000000) := imul_nn (19086821/1250000000) (37632219/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4969472973/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4997673693/10000000000) := imul_nn (4969472973/10000000000) (4997673693/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17186704901/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17291150877/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15251162477/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7672296583/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1866857/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1874839/1048576) := imul_nn (1866857/1048576) (1874839/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1827/1024) (3991/1048576) (by norm_num) hx5
  have hc5 : (-430975047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2080464061/10000000000) := cos_encl2 _ (1827/1024) (isub (-430975047/2000000000) (-2080464061/10000000000) (imul_py (-1058838659/5000000000) (-1058830989/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37197917/10000000000) (37197917/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (244126733/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1956252071/2000000000) := sin_encl2 _ (1827/1024) (iadd (244126733/250000000) (1956252071/2000000000) (imul_nn (4886564721/5000000000) (9773200233/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4030061/5000000000) (4030061/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-240922469/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-924580451/10000000000) := imul_px (-240922469/2500000000) (-924580451/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4339701113/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4374314309/10000000000) := imul_nn (4339701113/10000000000) (4374314309/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (648920601/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8183285213/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1959086359/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (788756299/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2078407/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2087225/1048576) := imul_nn (2078407/1048576) (2087225/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1017/512) (4409/1048576) (by norm_num) hx6
  have hc6 : (-4075234639/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3998260287/10000000000) := cos_encl2 _ (1017/512) (isub (-4075234639/10000000000) (-3998260287/10000000000) (imul_py (-2018382653/5000000000) (-201836481/500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38469333/10000000000) (38469333/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9131963287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1833198269/2000000000) := sin_encl2 _ (1017/512) (iadd (9131963287/10000000000) (1833198269/2000000000) (imul_nn (9148936877/10000000000) (1829803551/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1697359/1000000000) (1697359/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1663708121/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1620897731/10000000000) := imul_px (-1663708121/10000000000) (-1620897731/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3702104793/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1871000763/5000000000) := imul_nn (3702104793/10000000000) (1871000763/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1819913363/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2949134539/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23292968383/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23460909001/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1128615/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1133401/524288) := imul_nn (1128615/524288) (1133401/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2209/1024) (2393/524288) (by norm_num) hx7
  have hc7 : (-1392982283/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5495837663/10000000000) := cos_encl2 _ (2209/1024) (isub (-1392982283/2500000000) (-5495837663/10000000000) (imul_py (-276695611/500000000) (-221354183/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2376057/625000000) (2376057/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1660773893/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8354472937/10000000000) := sin_encl2 _ (2209/1024) (iadd (1660773893/2000000000) (8354472937/10000000000) (imul_nn (416456391/500000000) (4164607291/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5051671/2000000000) (5051671/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1052996027/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1030750459/5000000000) := imul_px (-1052996027/5000000000) (-1030750459/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3114799887/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (631539031/2000000000) := imul_nn (3114799887/10000000000) (631539031/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (249066297/200000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12684171777/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2640776827/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6654651039/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2411957/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2422347/1048576) := imul_nn (2411957/1048576) (2422347/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4721/2048) (5195/1048576) (by norm_num) hx8
  have hc8 : (-6738040281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6664411211/10000000000) := cos_encl2 _ (4721/2048) (isub (-6738040281/10000000000) (-6664411211/10000000000) (imul_py (-1675316717/2500000000) (-418824039/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36773413/10000000000) (36773413/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (230911749/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7455667747/10000000000) := sin_encl2 _ (4721/2048) (iadd (230911749/312500000) (7455667747/10000000000) (imul_nn (742237631/1000000000) (1484493481/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16600171/5000000000) (16600171/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2382257951/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1168581337/5000000000) := imul_px (-2382257951/10000000000) (-1168581337/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (518266527/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2635977677/10000000000) := imul_nn (518266527/2000000000) (2635977677/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10071056899/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10347009103/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5799820181/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29254581833/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (159297/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159999/65536) := imul_nn (159297/65536) (159999/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4989/2048) (351/65536) (by norm_num) hx9
  have hc9 : (-7647231921/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7577662021/10000000000) := cos_encl2 _ (4989/2048) (isub (-7647231921/10000000000) (-7577662021/10000000000) (imul_py (-7612501563/10000000000) (-7612392379/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17365179/5000000000) (17365179/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6443718943/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631338639/2500000000) := sin_encl2 _ (4989/2048) (iadd (6443718943/10000000000) (1631338639/2500000000) (imul_nn (3242245123/5000000000) (6484583253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40771303/10000000000) (40771303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2549078523/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-313037433/1250000000) := imul_px (-2549078523/10000000000) (-313037433/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (2129548909/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2175119223/10000000000) := imul_nn (2129548909/10000000000) (2175119223/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (940247297/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7842709639/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15564324907/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (491089079/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2682503/1048576) := imul_nn (2670969/1048576) (2682503/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1307/512) (5767/1048576) (by norm_num) hx10
  have hc10 : (-1669260047/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285080929/10000000000) := cos_encl2 _ (1307/512) (isub (-1669260047/2000000000) (-8285080929/10000000000) (imul_py (-8315753467/10000000000) (-8315627697/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1909173/625000000) (1909173/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5508300263/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (559985489/1000000000) := sin_encl2 _ (1307/512) (iadd (5508300263/10000000000) (559985489/1000000000) (imul_nn (222161423/400000000) (2777059789/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-2858457/625000000) (2858457/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-164958319/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-129825601/500000000) := imul_px (-164958319/625000000) (-129825601/500000000) hp10 hc10 (by norm_num)
  have hi10 : (1726279799/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (70833217/400000000) := imul_nn (1726279799/10000000000) (70833217/400000000) hp10 hs10 (by norm_num)
  have hS10 : (610330659/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5246197619/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32854929613/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33200531481/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1390671/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1396657/524288) := imul_nn (1390671/524288) (1396657/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1361/512) (2993/524288) (by norm_num) hx11
  have hc11 : (-8880779211/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8827568847/10000000000) := cos_encl2 _ (1361/512) (isub (-8880779211/10000000000) (-8827568847/10000000000) (imul_py (-1106780771/1250000000) (-885410189/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-26533043/10000000000) (26533043/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (919441639/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (939675261/2000000000) := sin_encl2 _ (1361/512) (iadd (919441639/2000000000) (939675261/2000000000) (imul_nn (2323877191/5000000000) (2323915059/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-50546187/10000000000) (50546187/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-669414191/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1318398349/5000000000) := imul_px (-669414191/2500000000) (-1318398349/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1373187069/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (141661433/1000000000) := imul_nn (1373187069/10000000000) (141661433/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (551247127/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2609400921/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17114058341/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34617145811/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2882459/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2894949/1048576) := imul_nn (2882459/1048576) (2894949/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2821/1024) (6245/1048576) (by norm_num) hx12
  have hc12 : (-371360433/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4619461777/5000000000) := cos_encl2 _ (2821/1024) (isub (-371360433/400000000) (-4619461777/5000000000) (imul_py (-4630774659/5000000000) (-9261385061/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22461507/10000000000) (22461507/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3716206789/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30612733/80000000) := sin_encl2 _ (2821/1024) (iadd (3716206789/10000000000) (30612733/80000000) (imul_nn (3771365763/10000000000) (3771432651/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27579487/5000000000) (27579487/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2680064687/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2641283209/10000000000) := imul_px (-2680064687/10000000000) (-2641283209/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1062413227/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1104642517/10000000000) := imul_nn (1062413227/10000000000) (1104642517/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-475076179/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1992643/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35290529909/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4465223541/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (743709/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (746979/262144) := imul_nn (743709/262144) (746979/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5823/2048) (1635/262144) (by norm_num) hx13
  have hc13 : (-1197077027/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9539765887/10000000000) := cos_encl2 _ (5823/2048) (isub (-1197077027/1250000000) (-9539765887/10000000000) (imul_py (-1194785501/1250000000) (-1911619619/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1145763/625000000) (1145763/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1439790147/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (119954723/400000000) := sin_encl2 _ (5823/2048) (iadd (1439790147/5000000000) (119954723/400000000) (imul_nn (2939195599/10000000000) (293925277/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11923061/2000000000) (11923061/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2656076873/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2619476129/10000000000) := imul_px (-2656076873/10000000000) (-2619476129/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (6177261/78125000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (415868401/5000000000) := imul_nn (6177261/78125000) (415868401/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-782788263/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2651358417/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36081219317/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3655352513/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (382659/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (384317/131072) := imul_nn (382659/131072) (384317/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (749/256) (829/131072) (by norm_num) hx14
  have hc14 : (-4890786741/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9754290379/10000000000) := cos_encl2 _ (749/256) (isub (-4890786741/5000000000) (-9754290379/10000000000) (imul_py (-4884014809/5000000000) (-9767834243/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1692983/1250000000) (1692983/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (259947181/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (550795331/2500000000) := sin_encl2 _ (749/256) (iadd (259947181/1250000000) (550795331/2500000000) (imul_nn (214135797/1000000000) (1070700401/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-30890261/5000000000) (30890261/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1307118443/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2580205951/10000000000) := imul_px (-1307118443/5000000000) (-2580205951/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (137522513/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (117765059/2000000000) := imul_nn (137522513/2500000000) (117765059/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2872694969/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-326972773/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36631309369/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1485694017/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3140937/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3154615/1048576) := imul_nn (3140937/1048576) (3154615/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1537/512) (6839/1048576) (by norm_num) hx15
  have hc15 : (-9911740303/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1236671717/1250000000) := cos_encl2 _ (1537/512) (isub (-9911740303/10000000000) (-1236671717/1250000000) (imul_py (-2475665583/2500000000) (-9902451707/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-9077971/10000000000) (9077971/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (82952817/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (45514017/312500000) := sin_encl2 _ (1537/512) (iadd (82952817/625000000) (45514017/312500000) (imul_nn (278366401/2000000000) (1391861611/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64586933/10000000000) (64586933/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2559201793/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2527577317/10000000000) := imul_px (-2559201793/10000000000) (-2527577317/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (84771753/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (376053611/10000000000) := imul_nn (84771753/2500000000) (376053611/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8304591731/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1551828337/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36970396381/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (9379601009/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3216167/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3229913/1048576) := imul_nn (3216167/1048576) (3229913/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6295/2048) (6873/1048576) (by norm_num) hx16
  have hc16 : (-9981427139/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-199446469/200000000) := cos_encl2 _ (6295/2048) (isub (-9981427139/10000000000) (-199446469/200000000) (imul_py (-1995396491/2000000000) (-4988384067/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1111171/2500000000) (1111171/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (306345681/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (37174813/500000000) := sin_encl2 _ (6295/2048) (iadd (306345681/5000000000) (37174813/500000000) (imul_nn (678086527/10000000000) (135620219/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13079033/2000000000) (13079033/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-99814319/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-308278029/1250000000) := imul_px (-99814319/400000000) (-308278029/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (151522791/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (92937077/5000000000) := imul_nn (151522791/10000000000) (92937077/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5399974853/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-10225365917/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (9280479793/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3770427819/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3286491/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3300901/1048576) := imul_nn (3286491/1048576) (3300901/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6433/2048) (7205/1048576) (by norm_num) hx17
  have hc17 : (-10000031791/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9999729843/10000000000) := cos_encl2 _ (6433/2048) (isub (-10000031791/10000000000) (-9999729843/10000000000) (imul_py (-2499999713/2500000000) (-4999881391/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-32939/10000000000) (32939/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31959309/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (73505951/10000000000) := sin_encl2 _ (6433/2048) (iadd (-31959309/5000000000) (73505951/10000000000) (imul_nn (4793609/10000000000) (1198431/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-68712227/10000000000) (68712227/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-242536541/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2398595977/10000000000) := imul_px (-242536541/1000000000) (-2398595977/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-1937819/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (17827823/10000000000) := imul_px (-1937819/1250000000) (17827823/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3306328779/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6311980947/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1855320831/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (37722106013/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3352487/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3367001/1048576) := imul_nn (3352487/1048576) (3367001/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3281/1024) (7257/1048576) (by norm_num) hx18
  have hc18 : (-2496198213/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2493976803/2500000000) := cos_encl2 _ (3281/1024) (isub (-2496198213/2500000000) (-2493976803/2500000000) (imul_py (-9980469543/10000000000) (-9980230521/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-4323309/10000000000) (4323309/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-693755073/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-555594153/10000000000) := sin_encl2 _ (3281/1024) (iadd (-693755073/10000000000) (-555594153/10000000000) (imul_py (-312341047/5000000000) (-156166783/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-69072979/10000000000) (69072979/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1176719797/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2324943929/10000000000) := imul_px (-1176719797/5000000000) (-2324943929/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-163519733/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-129484489/10000000000) := imul_px (-163519733/10000000000) (-129484489/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1557875471/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-14948905823/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (36942896887/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (9398155381/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3415455/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3429985/1048576) := imul_nn (3415455/1048576) (3429985/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6685/2048) (7265/1048576) (by norm_num) hx19
  have hc19 : (-24833627/25000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1239533879/1250000000) := cos_encl2 _ (6685/2048) (isub (-24833627/25000000) (-1239533879/1250000000) (imul_py (-396999201/400000000) (-9924741807/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-338831/400000000) (338831/400000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-322843289/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-576907237/5000000000) := sin_encl2 _ (6685/2048) (iadd (-322843289/2500000000) (-576907237/5000000000) (imul_py (-152826061/1250000000) (-611289571/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-17191167/2500000000) (17191167/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-569722873/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2248931311/10000000000) := imul_px (-569722873/2500000000) (-2248931311/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-296261527/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-52335187/2000000000) := imul_px (-296261527/10000000000) (-52335187/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-8928823101/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-8598918567/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (229041471/62500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (37330945589/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3475011/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3490237/1048576) := imul_nn (3475011/1048576) (3490237/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3401/1024) (7613/1048576) (by norm_num) hx20
  have hc20 : (-615747277/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1965148847/2000000000) := cos_encl2 _ (3401/1024) (isub (-615747277/625000000) (-1965148847/2000000000) (imul_py (-9838979993/10000000000) (-4919360337/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-12976439/10000000000) (12976439/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-23234287/125000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-857913757/5000000000) := sin_encl2 _ (3401/1024) (iadd (-23234287/125000000) (-857913757/5000000000) (imul_py (-1787308791/10000000000) (-1787261683/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-71434169/10000000000) (71434169/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-137685367/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-135721323/625000000) := imul_px (-137685367/625000000) (-135721323/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-207813917/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-379206907/10000000000) := imul_px (-207813917/5000000000) (-379206907/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10030306037/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9684689151/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (18115503763/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (18475869341/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (882829/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (886643/262144) := imul_nn (882829/262144) (886643/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (27/8) (1907/262144) (by norm_num) hx21
  have hc21 : (-1218208153/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2427939067/2500000000) := cos_encl2 _ (27/8) (isub (-1218208153/1250000000) (-2427939067/2500000000) (imul_py (-486441973/500000000) (-608036377/625000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-4206441/2500000000) (4206441/2500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-238371181/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1121051619/5000000000) := sin_encl2 _ (27/8) (iadd (-238371181/1000000000) (-1121051619/5000000000) (imul_py (-3700701/16000000) (-2312876923/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-14154737/2000000000) (14154737/2000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2126679853/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-2094222943/10000000000) := imul_px (-2126679853/10000000000) (-2094222943/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-130042223/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-483482483/10000000000) := imul_px (-130042223/2500000000) (-483482483/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22187291927/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-4292720249/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (17855419317/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (36468256199/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3585569/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3600863/1048576) := imul_nn (3585569/1048576) (3600863/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3509/1024) (7647/1048576) (by norm_num) hx22
  have hc22 : (-4808333851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1915076239/2000000000) := cos_encl2 _ (3509/1024) (isub (-4808333851/5000000000) (-1915076239/2000000000) (imul_py (-239903801/250000000) (-9595896857/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-10257831/5000000000) (10257831/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-720785439/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2743102319/10000000000) := sin_encl2 _ (3509/1024) (iadd (-720785439/2500000000) (-2743102319/10000000000) (imul_py (-1406579721/5000000000) (-2813084633/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-34991157/5000000000) (34991157/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1025140947/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-2016975543/10000000000) := imul_px (-1025140947/5000000000) (-2016975543/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-614688323/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-577812013/10000000000) := imul_px (-614688323/10000000000) (-577812013/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-24237573821/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-5870144197/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (35096150311/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (17945222093/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3637133/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3652723/1048576) := imul_nn (3637133/1048576) (3652723/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7119/2048) (7795/1048576) (by norm_num) hx23
  have hc23 : (-591888139/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4710570669/5000000000) := cos_encl2 _ (7119/2048) (isub (-591888139/625000000) (-4710570669/5000000000) (imul_py (-4722903141/5000000000) (-29517329/31250000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-12201971/5000000000) (12201971/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-838253551/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1606242649/5000000000) := sin_encl2 _ (7119/2048) (iadd (-838253551/2500000000) (-1606242649/5000000000) (imul_py (-1641397553/5000000000) (-820676099/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-35109549/5000000000) (35109549/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-246834603/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-970264267/5000000000) := imul_px (-246834603/1250000000) (-970264267/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-699152319/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-66169471/1000000000) := imul_px (-699152319/10000000000) (-66169471/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (-5242450129/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-12710552661/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (4299624749/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (8807187369/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3686037/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3702123/1048576) := imul_nn (3686037/1048576) (3702123/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7215/2048) (8043/1048576) (by norm_num) hx24
  have hc24 : (-4655076867/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-9252785293/10000000000) := cos_encl2 _ (7215/2048) (isub (-4655076867/5000000000) (-9252785293/10000000000) (imul_py (-1856321207/2000000000) (-36255207/39062500) pt66.1 hd24.1 (by norm_num)) (imul_nx (-28547699/10000000000) (28547699/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1896496437/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-912624019/2500000000) := sin_encl2 _ (7215/2048) (iadd (-1896496437/5000000000) (-912624019/2500000000) (imul_py (-3721799219/10000000000) (-3721689731/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-14238731/2000000000) (14238731/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-29694193/156250000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1865413497/10000000000) := imul_px (-29694193/156250000) (-1865413497/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-774241909/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-735960517/10000000000) := imul_px (-774241909/10000000000) (-735960517/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28112678997/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-27286518819/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (33622756083/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (34492788959/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3733715/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3749677/1048576) := imul_nn (3733715/1048576) (3749677/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1827/512) (7981/1048576) (by norm_num) hx25
  have hc25 : (-4567296941/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-9071319551/10000000000) := cos_encl2 _ (1827/512) (isub (-4567296941/5000000000) (-9071319551/10000000000) (imul_py (-2275772139/2500000000) (-9102824877/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-15752663/5000000000) (15752663/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-4208582999/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1017472721/2500000000) := sin_encl2 _ (1827/512) (iadd (-4208582999/10000000000) (-1017472721/2500000000) (imul_py (-4139296891/10000000000) (-129349281/312500000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-17321527/2500000000) (17321527/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1826920301/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-895796547/5000000000) := imul_px (-1826920301/10000000000) (-895796547/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-841717303/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-401903403/5000000000) := imul_px (-841717303/10000000000) (-401903403/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-14969799649/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29078111913/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (1639051939/500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (33688982153/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (3779163/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3795365/1048576) := imul_nn (3779163/1048576) (3795365/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7397/2048) (8101/1048576) (by norm_num) hx26
  have hc26 : (-1118709179/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8879399151/10000000000) := cos_encl2 _ (7397/2048) (isub (-1118709179/1250000000) (-8879399151/10000000000) (imul_py (-4457334657/5000000000) (-8914403269/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-17502059/5000000000) (17502059/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-91994597/200000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4461850231/10000000000) := sin_encl2 _ (7397/2048) (iadd (-91994597/200000000) (-4461850231/10000000000) (imul_py (-4530857649/10000000000) (-35396269/78125000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-68872201/10000000000) (68872201/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1755176559/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1719369747/10000000000) := imul_px (-1755176559/10000000000) (-1719369747/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-180416371/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-431987017/5000000000) := imul_px (-180416371/2000000000) (-431987017/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-31694775857/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1539874083/500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1275158277/400000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (32825008119/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (477891/131072) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (479933/131072) := imul_nn (477891/131072) (479933/131072) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7483/2048) (1021/131072) (by norm_num) hx27
  have hc27 : (-875478361/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-8678163821/10000000000) := cos_encl2 _ (7483/2048) (isub (-875478361/1000000000) (-8678163821/10000000000) (imul_py (-8716605943/10000000000) (-544771343/625000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-38177667/10000000000) (38177667/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-4968998941/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4833052291/10000000000) := sin_encl2 _ (7483/2048) (iadd (-4968998941/10000000000) (-4833052291/10000000000) (imul_py (-1225274991/2500000000) (-1225237817/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-67898977/10000000000) (67898977/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1684860079/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-164874817/1000000000) := imul_px (-1684860079/10000000000) (-164874817/1000000000) hp27 hc27 (by norm_num)
  have hi27 : (-478142483/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-918222597/10000000000) := imul_px (-478142483/5000000000) (-918222597/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-1043113623/312500000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-3244622983/1000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (30922671959/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (15953392761/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (1932433/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1940847/524288) := imul_nn (1932433/524288) (1940847/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7565/2048) (4207/524288) (by norm_num) hx28
  have hc28 : (-8555532651/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2117766789/2500000000) := cos_encl2 _ (7565/2048) (isub (-8555532651/10000000000) (-2117766789/2500000000) (imul_py (-1702687389/2000000000) (-4256581431/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-21047853/5000000000) (21047853/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-531439709/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2588800443/5000000000) := sin_encl2 _ (7565/2048) (iadd (-531439709/1000000000) (-2588800443/5000000000) (imul_py (-1049216687/2000000000) (-5245914541/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-13662731/2000000000) (13662731/2000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-101052801/625000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1580177279/10000000000) := imul_px (-101052801/625000000) (-1580177279/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-62770459/625000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-965820141/10000000000) := imul_px (-62770459/625000000) (-965820141/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-2187280047/625000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34026407109/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (5983668923/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (30940965381/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (3905909/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3922571/1048576) := imul_nn (3905909/1048576) (3922571/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7645/2048) (8331/1048576) (by norm_num) hx29
  have hc29 : (-4173179837/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-8257517317/10000000000) := cos_encl2 _ (7645/2048) (isub (-4173179837/5000000000) (-8257517317/10000000000) (imul_py (-8302069511/10000000000) (-207545187/250000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-44290163/10000000000) (44290163/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-564051351/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-550841667/1000000000) := sin_encl2 _ (7645/2048) (iadd (-564051351/1000000000) (-550841667/1000000000) (imul_py (-5574553063/10000000000) (-5574377117/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-65960447/10000000000) (65960447/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-774940589/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-302668837/2000000000) := imul_px (-774940589/5000000000) (-302668837/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-261854451/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-63095011/625000000) := imul_px (-261854451/2500000000) (-63095011/625000000) hp29 hs29 (by norm_num)
  have hS29 : (-3654636193/1000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17769875647/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (28870926811/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5986289041/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (3945265/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (3962063/1048576) := imul_nn (3945265/1048576) (3962063/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (3861/1024) (8399/1048576) (by norm_num) hx30
  have hc30 : (-406689067/500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2009820617/2500000000) := cos_encl2 _ (3861/1024) (isub (-406689067/500000000) (-2009820617/2500000000) (imul_py (-2021665403/2500000000) (-2021600549/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-2944983/625000000) (2944983/625000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-5947451737/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-5817716149/10000000000) := sin_encl2 _ (3861/1024) (iadd (-5947451737/10000000000) (-5817716149/10000000000) (imul_py (-58826783/100000000) (-2941244793/5000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-64773437/10000000000) (64773437/10000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1485019693/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-362098119/2500000000) := imul_px (-1485019693/10000000000) (-362098119/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-1085852027/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-26203633/250000000) := imul_px (-1085852027/10000000000) (-26203633/250000000) hp30 hs30 (by norm_num)
  have hS30 : (-38031381623/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-3698814377/1000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (868283587/312500000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (5776659977/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (3983381/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4000747/1048576) := imul_nn (3983381/1048576) (4000747/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (7797/2048) (8683/1048576) (by norm_num) hx31
  have hc31 : (-791698981/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-488403497/625000000) := cos_encl2 _ (7797/2048) (isub (-791698981/1000000000) (-488403497/625000000) (imul_py (-1966464431/2500000000) (-3932794019/5000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-25566043/5000000000) (25566043/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-6239945537/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6109463361/10000000000) := sin_encl2 _ (7797/2048) (iadd (-6239945537/10000000000) (-6109463361/10000000000) (imul_py (-6174810303/10000000000) (-1234919719/2000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-32567617/5000000000) (32567617/5000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-284386863/2000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1384815367/10000000000) := imul_px (-284386863/2000000000) (-1384815367/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1120728067/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-54133511/500000000) := imul_px (-1120728067/10000000000) (-54133511/500000000) hp31 hs31 (by norm_num)
  have hS31 : (-19726657969/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38372959137/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (26664346717/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (5560125933/2000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (4759146299/2500000000) (19726657969/10000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (5899486711/2000000000) (30884762019/10000000000) hT hI31 (by norm_num)
  have e3 := icmul (-8815992753/2000000000) (-42929276377/10000000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (2227027493/5000000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (7682143611/10000000000) := iadd (2227027493/5000000000) (7682143611/10000000000) (iadd (48534018751/10000000000) (12652854997/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1753206727/400000000) (-8490017209/2000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-13900314833/10000000000) (-6614007877/5000000000) hM hI31 (by norm_num)
  have f3 := icmul (-34742570077/10000000000) (-1678138841/500000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (2960624399/10000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (1238559773/2000000000) := isub (2960624399/10000000000) (1238559773/2000000000) (isub (-30602152421/10000000000) (-7137442803/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2227027493/5000000000)^2 ≤ PRe 31 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2960624399/10000000000)^2 ≤ PIm 31 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 31 σ t (1/2) (129/256) (711/640) (3013279/16777216) (2227027493/5000000000) (2960624399/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (177/160) ≤ t) (h4 : t ≤ (711/640)) : ZC σ t := by
  refine ⟨19, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (711/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp90 rp91 h1 h2
  have hx2 : (804041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (807735/1048576) := imul_nn (804041/1048576) (807735/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (787/1024) (1847/1048576) (by norm_num) hx2
  have hc2 : (7176905679/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1440280843/2000000000) := cos_encl2 _ (787/1024) (isub (7176905679/10000000000) (1440280843/2000000000) (imul_nn (718914937/1000000000) (1797290131/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12243691/10000000000) (12243691/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (867286879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6963632317/10000000000) := sin_encl2 _ (787/1024) (iadd (867286879/1250000000) (6963632317/10000000000) (imul_nn (3475479141/5000000000) (6950969067/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-50653/40000000) (50653/40000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1261857623/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5078393887/10000000000) := imul_nn (1261857623/2500000000) (5078393887/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (195184741/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (982143669/2000000000) := imul_nn (195184741/400000000) (982143669/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3761857623/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15078393887/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (195184741/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (982143669/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3 : (1274079/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1279777/1048576) := imul_nn (1274079/1048576) (1279777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1247/1024) (2849/1048576) (by norm_num) hx3
  have hc3 : (3431851151/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (348285321/1000000000) := cos_encl2 _ (1247/1024) (isub (3431851151/10000000000) (348285321/1000000000) (imul_nn (3457345799/10000000000) (1728679281/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3186831/1250000000) (3186831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4686945231/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (939271251/1000000000) := sin_encl2 _ (1247/1024) (iadd (4686945231/5000000000) (939271251/1000000000) (imul_nn (1172910521/1250000000) (2345829701/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4696853/5000000000) (4696853/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (982223267/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2002215817/10000000000) := imul_nn (982223267/5000000000) (2002215817/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5365764953/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (539966413/1000000000) := imul_nn (5365764953/10000000000) (539966413/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (8505938513/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2135076213/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5122691739/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (412415299/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4 : (803815/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (807449/524288) := imul_nn (803815/524288) (807449/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3147/2048) (1817/524288) (by norm_num) hx4
  have hc4 : (76761867/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376322099/10000000000) := cos_encl2 _ (3147/2048) (isub (76761867/2500000000) (376322099/10000000000) (imul_nn (341683757/10000000000) (34168581/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34636289/10000000000) (34636289/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9992916651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9995345001/10000000000) := sin_encl2 _ (3147/2048) (iadd (9992916651/10000000000) (9995345001/10000000000) (imul_nn (624631301/625000000) (2498540209/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-236833/2000000000) (236833/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (151869941/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (46786231/2500000000) := imul_nn (151869941/10000000000) (46786231/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (617829417/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (497068357/1000000000) := imul_nn (617829417/1250000000) (497068357/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (17163746967/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4316938657/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7594009407/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3056213209/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp96 rp97 h1 h2
  have hx5 : (1866857/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1874839/1048576) := imul_nn (1866857/1048576) (1874839/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1827/1024) (3991/1048576) (by norm_num) hx5
  have hc5 : (-430975047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2080464061/10000000000) := cos_encl2 _ (1827/1024) (isub (-430975047/2000000000) (-2080464061/10000000000) (imul_py (-1058838659/5000000000) (-1058830989/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37197917/10000000000) (37197917/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (244126733/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1956252071/2000000000) := sin_encl2 _ (1827/1024) (iadd (244126733/250000000) (1956252071/2000000000) (imul_nn (4886564721/5000000000) (9773200233/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4030061/5000000000) (4030061/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-191530043/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-183757211/2000000000) := imul_px (-191530043/2000000000) (-183757211/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4312503967/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2173449749/5000000000) := imul_nn (4312503967/10000000000) (2173449749/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1012881047/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16348968573/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19500522781/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19627965543/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6 : (2078407/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2087225/1048576) := imul_nn (2078407/1048576) (2087225/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1017/512) (4409/1048576) (by norm_num) hx6
  have hc6 : (-4075234639/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3998260287/10000000000) := cos_encl2 _ (1017/512) (isub (-4075234639/10000000000) (-3998260287/10000000000) (imul_py (-2018382653/5000000000) (-201836481/500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38469333/10000000000) (38469333/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9131963287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1833198269/2000000000) := sin_encl2 _ (1017/512) (iadd (9131963287/10000000000) (1833198269/2000000000) (imul_nn (9148936877/10000000000) (1829803551/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1697359/1000000000) (1697359/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-826052203/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1609592549/10000000000) := imul_px (-826052203/5000000000) (-1609592549/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3676283937/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1857951263/5000000000) := imul_nn (3676283937/10000000000) (1857951263/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7276996173/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1842422003/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11588403359/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23343868069/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp100 rp101 h1 h2
  have hx7 : (1128615/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1133401/524288) := imul_nn (1128615/524288) (1133401/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2209/1024) (2393/524288) (by norm_num) hx7
  have hc7 : (-1392982283/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5495837663/10000000000) := cos_encl2 _ (2209/1024) (isub (-1392982283/2500000000) (-5495837663/10000000000) (imul_py (-276695611/500000000) (-221354183/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2376057/625000000) (2376057/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1660773893/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8354472937/10000000000) := sin_encl2 _ (2209/1024) (iadd (1660773893/2000000000) (8354472937/10000000000) (imul_nn (416456391/500000000) (4164607291/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5051671/2000000000) (5051671/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2090044659/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2045890543/10000000000) := imul_px (-2090044659/10000000000) (-2045890543/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1545606789/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (783445963/2500000000) := imul_nn (1545606789/5000000000) (783445963/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (12463947687/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12693485481/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3283502537/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26477651921/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp102 rp103 h1 h2
  have hx8 : (2411957/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2422347/1048576) := imul_nn (2411957/1048576) (2422347/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4721/2048) (5195/1048576) (by norm_num) hx8
  have hc8 : (-6738040281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6664411211/10000000000) := cos_encl2 _ (4721/2048) (isub (-6738040281/10000000000) (-6664411211/10000000000) (imul_py (-1675316717/2500000000) (-418824039/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36773413/10000000000) (36773413/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (230911749/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7455667747/10000000000) := sin_encl2 _ (4721/2048) (iadd (230911749/312500000) (7455667747/10000000000) (imul_nn (742237631/1000000000) (1484493481/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16600171/5000000000) (16600171/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1181492943/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-231825493/1000000000) := imul_px (-1181492943/5000000000) (-231825493/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (514073729/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1307326531/5000000000) := imul_nn (514073729/2000000000) (1307326531/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10100961801/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10375230551/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28838388941/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29092304983/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp104 rp105 h1 h2
  have hx9 : (159297/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159999/65536) := imul_nn (159297/65536) (159999/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4989/2048) (351/65536) (by norm_num) hx9
  have hc9 : (-7647231921/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7577662021/10000000000) := cos_encl2 _ (4989/2048) (isub (-7647231921/10000000000) (-7577662021/10000000000) (imul_py (-7612501563/10000000000) (-7612392379/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17365179/5000000000) (17365179/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6443718943/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631338639/2500000000) := sin_encl2 _ (4989/2048) (iadd (6443718943/10000000000) (1631338639/2500000000) (imul_nn (3242245123/5000000000) (6484583253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40771303/10000000000) (40771303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1263646757/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-620724343/2500000000) := imul_px (-1263646757/5000000000) (-620724343/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (131959343/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (539132539/2500000000) := imul_nn (131959343/625000000) (539132539/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (7573668287/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7892333179/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30949738429/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31248835139/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp106 rp107 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2682503/1048576) := imul_nn (2670969/1048576) (2682503/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1307/512) (5767/1048576) (by norm_num) hx10
  have hc10 : (-1669260047/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285080929/10000000000) := cos_encl2 _ (1307/512) (isub (-1669260047/2000000000) (-8285080929/10000000000) (imul_py (-8315753467/10000000000) (-8315627697/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1909173/625000000) (1909173/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5508300263/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (559985489/1000000000) := sin_encl2 _ (1307/512) (iadd (5508300263/10000000000) (559985489/1000000000) (imul_nn (222161423/400000000) (2777059789/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-2858457/625000000) (2858457/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-6539251/25000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1286631021/5000000000) := imul_px (-6539251/25000000) (-1286631021/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (213852769/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1754974331/10000000000) := imul_nn (213852769/1250000000) (1754974331/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4957967887/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5319071137/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32660560581/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3300380947/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11 : (1390671/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1396657/524288) := imul_nn (1390671/524288) (1396657/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1361/512) (2993/524288) (by norm_num) hx11
  have hc11 : (-8880779211/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8827568847/10000000000) := cos_encl2 _ (1361/512) (isub (-8880779211/10000000000) (-8827568847/10000000000) (imul_py (-1106780771/1250000000) (-885410189/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-26533043/10000000000) (26533043/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (919441639/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (939675261/2000000000) := sin_encl2 _ (1361/512) (iadd (919441639/2000000000) (939675261/2000000000) (imul_nn (2323877191/5000000000) (2323915059/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-50546187/10000000000) (50546187/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2652693293/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2612213259/10000000000) := imul_px (-2652693293/10000000000) (-2612213259/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (680192271/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (701703703/5000000000) := imul_nn (680192271/5000000000) (701703703/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1152637297/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1353428939/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34020945123/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8601804219/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp110 rp111 h1 h2
  have hx12 : (2882459/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2894949/1048576) := imul_nn (2882459/1048576) (2894949/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2821/1024) (6245/1048576) (by norm_num) hx12
  have hc12 : (-371360433/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4619461777/5000000000) := cos_encl2 _ (2821/1024) (isub (-371360433/400000000) (-4619461777/5000000000) (imul_py (-4630774659/5000000000) (-9261385061/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22461507/10000000000) (22461507/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3716206789/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30612733/80000000) := sin_encl2 _ (2821/1024) (iadd (3716206789/10000000000) (30612733/80000000) (imul_nn (3771365763/10000000000) (3771432651/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27579487/5000000000) (27579487/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2654175817/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-104630759/400000000) := imul_px (-2654175817/10000000000) (-104630759/400000000) hp12 hc12 (by norm_num)
  have hi12 : (526075271/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1093971899/10000000000) := imul_nn (526075271/5000000000) (1093971899/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-348901223/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (91088903/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7014619133/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1420047551/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp112 rp113 h1 h2
  have hx13 : (743709/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (746979/262144) := imul_nn (743709/262144) (746979/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5823/2048) (1635/262144) (by norm_num) hx13
  have hc13 : (-1197077027/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9539765887/10000000000) := cos_encl2 _ (5823/2048) (isub (-1197077027/1250000000) (-9539765887/10000000000) (imul_py (-1194785501/1250000000) (-1911619619/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1145763/625000000) (1145763/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1439790147/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (119954723/400000000) := sin_encl2 _ (5823/2048) (iadd (1439790147/5000000000) (119954723/400000000) (imul_nn (2939195599/10000000000) (293925277/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11923061/2000000000) (11923061/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-262959753/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1296680973/5000000000) := imul_px (-262959753/1000000000) (-1296680973/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (195701709/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (205861233/2500000000) := imul_nn (195701709/2500000000) (205861233/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2978498753/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2502273043/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35855902501/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36324633707/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp114 rp115 h1 h2
  have hx14 : (382659/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (384317/131072) := imul_nn (382659/131072) (384317/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (749/256) (829/131072) (by norm_num) hx14
  have hc14 : (-4890786741/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9754290379/10000000000) := cos_encl2 _ (749/256) (isub (-4890786741/5000000000) (-9754290379/10000000000) (imul_py (-4884014809/5000000000) (-9767834243/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1692983/1250000000) (1692983/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (259947181/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (550795331/2500000000) := sin_encl2 _ (749/256) (iadd (259947181/1250000000) (550795331/2500000000) (imul_nn (214135797/1000000000) (1070700401/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-30890261/5000000000) (30890261/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-646856449/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-638435871/2500000000) := imul_px (-646856449/2500000000) (-638435871/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (108889671/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (29139321/500000000) := imul_nn (108889671/2000000000) (29139321/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-5565924549/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5056016527/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4550043857/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36907420127/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp116 rp117 h1 h2
  have hx15 : (3140937/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3154615/1048576) := imul_nn (3140937/1048576) (3154615/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1537/512) (6839/1048576) (by norm_num) hx15
  have hc15 : (-9911740303/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1236671717/1250000000) := cos_encl2 _ (1537/512) (isub (-9911740303/10000000000) (-1236671717/1250000000) (imul_py (-2475665583/2500000000) (-9902451707/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-9077971/10000000000) (9077971/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (82952817/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (45514017/312500000) := sin_encl2 _ (1537/512) (iadd (82952817/625000000) (45514017/312500000) (imul_nn (278366401/2000000000) (1391861611/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64586933/10000000000) (64586933/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2532272597/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2500980483/10000000000) := imul_px (-2532272597/10000000000) (-2500980483/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (67103783/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (372096587/10000000000) := imul_nn (67103783/2000000000) (372096587/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4049098573/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-755699701/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36735869771/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (18639758357/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16 : (3216167/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3229913/1048576) := imul_nn (3216167/1048576) (3229913/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6295/2048) (6873/1048576) (by norm_num) hx16
  have hc16 : (-9981427139/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-199446469/200000000) := cos_encl2 _ (6295/2048) (isub (-9981427139/10000000000) (-199446469/200000000) (imul_py (-1995396491/2000000000) (-4988384067/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1111171/2500000000) (1111171/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (306345681/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (37174813/500000000) := sin_encl2 _ (6295/2048) (iadd (306345681/5000000000) (37174813/500000000) (imul_nn (678086527/10000000000) (135620219/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13079033/2000000000) (13079033/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-617119653/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2439657667/10000000000) := imul_px (-617119653/2500000000) (-2439657667/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (149890563/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (36774393/2000000000) := imul_nn (149890563/10000000000) (36774393/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5283337879/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-9996654677/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18442880167/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (37463388679/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp120 rp121 h1 h2
  have hx17 : (3286491/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3300901/1048576) := imul_nn (3286491/1048576) (3300901/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6433/2048) (7205/1048576) (by norm_num) hx17
  have hc17 : (-10000031791/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9999729843/10000000000) := cos_encl2 _ (6433/2048) (isub (-10000031791/10000000000) (-9999729843/10000000000) (imul_py (-2499999713/2500000000) (-4999881391/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-32939/10000000000) (32939/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31959309/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (73505951/10000000000) := sin_encl2 _ (6433/2048) (iadd (-31959309/5000000000) (73505951/10000000000) (imul_nn (4793609/10000000000) (1198431/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-68712227/10000000000) (68712227/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-479734277/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2372196601/10000000000) := imul_px (-479734277/2000000000) (-2372196601/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-1916491/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (17631607/10000000000) := imul_px (-1916491/1250000000) (17631607/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-12965347143/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6184425639/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (18435214203/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (18740510143/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp122 rp123 h1 h2
  have hx18 : (3352487/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3367001/1048576) := imul_nn (3352487/1048576) (3367001/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3281/1024) (7257/1048576) (by norm_num) hx18
  have hc18 : (-2496198213/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2493976803/2500000000) := cos_encl2 _ (3281/1024) (isub (-2496198213/2500000000) (-2493976803/2500000000) (imul_py (-9980469543/10000000000) (-9980230521/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-4323309/10000000000) (4323309/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-693755073/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-555594153/10000000000) := sin_encl2 _ (3281/1024) (iadd (-693755073/10000000000) (-555594153/10000000000) (imul_py (-312341047/5000000000) (-156166783/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-69072979/10000000000) (69072979/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2327017757/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1149420861/5000000000) := imul_px (-2327017757/10000000000) (-1149420861/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-161683913/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-128030763/10000000000) := imul_px (-161683913/10000000000) (-128030763/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-152923649/100000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-14667693/10000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (36708744493/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (37352989523/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp124 rp125 h1 h2
  have hx19 : (3415455/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3429985/1048576) := imul_nn (3415455/1048576) (3429985/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6685/2048) (7265/1048576) (by norm_num) hx19
  have hc19 : (-24833627/25000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1239533879/1250000000) := cos_encl2 _ (6685/2048) (isub (-24833627/25000000) (-1239533879/1250000000) (imul_py (-396999201/400000000) (-9924741807/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-338831/400000000) (338831/400000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-322843289/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-576907237/5000000000) := sin_encl2 _ (6685/2048) (iadd (-322843289/2500000000) (-576907237/5000000000) (imul_py (-152826061/1250000000) (-611289571/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-17191167/2500000000) (17191167/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2252830507/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-22232127/100000000) := imul_px (-2252830507/10000000000) (-22232127/100000000) hp19 hc19 (by norm_num)
  have hi19 : (-58574707/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-64670857/2500000000) := imul_px (-58574707/2000000000) (-64670857/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-17545195407/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-168909057/100000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (18207935479/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (7418861219/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (8313492649/10000000000) (1088007723/1250000000) hM hS19 (by norm_num)
  have e2 := imul_nn (40285057247/10000000000) (20604727839/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-42803779633/10000000000) (-422410413/100000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (5794770263/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (3836238081/5000000000) := iadd (5794770263/10000000000) (3836238081/5000000000) (iadd (6074818737/1250000000) (24956758731/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19491615523/10000000000) (-1868556443/1000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-3680450683/2000000000) (-17923436487/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-1112919433/2000000000) (-1228746283/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (209175381/625000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (105625723/200000000) := isub (209175381/625000000) (105625723/200000000) (isub (-392044759/2500000000) (-56662203/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5794770263/10000000000)^2 ≤ PRe 19 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (209175381/625000000)^2 ≤ PIm 19 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 19 σ t (129/256) (65/128) (711/640) (237809/1048576) (5794770263/10000000000) (209175381/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (711/640) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨37, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (711/640) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (100883/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100883/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (395/512) (237/131072) (by norm_num) hx2
  have hc2 : (7156147273/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3590686037/5000000000) := cos_encl2 _ (395/512) (isub (7156147273/10000000000) (3590686037/5000000000) (imul_nn (7168753813/10000000000) (3584382767/5000000000) pt126.1 hd2.1 (by norm_num)) (imul_px (-630327/500000000) (630327/500000000) pt126.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6959027479/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3492481761/5000000000) := sin_encl2 _ (395/512) (iadd (6959027479/10000000000) (3492481761/5000000000) (imul_nn (6971989801/10000000000) (17430003/25000000) pt126.2 hd2.1 (by norm_num)) (imul_px (-6481161/5000000000) (6481161/5000000000) pt126.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2523238393/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5077998089/10000000000) := imul_nn (2523238393/5000000000) (5077998089/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4907468961/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2469558119/5000000000) := imul_nn (4907468961/10000000000) (2469558119/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7523238393/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15077998089/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4907468961/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2469558119/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (39993/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (40167/32768) := imul_nn (39993/32768) (40167/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2505/2048) (87/32768) (by norm_num) hx3
  have hc3 : (338193631/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3431872181/10000000000) := cos_encl2 _ (2505/2048) (isub (338193631/1000000000) (3431872181/10000000000) (imul_nn (3406898241/10000000000) (13627641/40000000) pt127.1 hd3.1 (by norm_num)) (imul_px (-24961931/10000000000) (24961931/10000000000) pt127.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4696337289/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9410798611/10000000000) := sin_encl2 _ (2505/2048) (iadd (4696337289/5000000000) (9410798611/10000000000) (imul_nn (376068801/400000000) (2350438291/2500000000) pt127.2 hd3.1 (by norm_num)) (imul_px (-9045447/10000000000) (9045447/10000000000) pt127.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1944199899/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (990696453/5000000000) := imul_nn (1944199899/10000000000) (990696453/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1349909881/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5433328697/10000000000) := imul_nn (1349909881/2500000000) (5433328697/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3398135337/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3411878199/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2061421697/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2074488987/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1614897/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1621967/1048576) := imul_nn (1614897/1048576) (1621967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3161/2048) (3535/1048576) (by norm_num) hx4
  have hc4 : (59914389/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (307058689/10000000000) := cos_encl2 _ (3161/2048) (isub (59914389/2500000000) (307058689/10000000000) (imul_nn (54671469/2000000000) (2733589/100000000) pt128.1 hd4.1 (by norm_num)) (imul_px (-33699789/10000000000) (33699789/10000000000) pt128.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4997642341/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997184607/10000000000) := sin_encl2 _ (3161/2048) (iadd (4997642341/5000000000) (9997184607/10000000000) (imul_nn (9996206241/10000000000) (1249532881/1250000000) pt128.2 hd4.1 (by norm_num)) (imul_px (-921559/10000000000) (921559/10000000000) pt128.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (23836319/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (76764691/5000000000) := imul_nn (23836319/2000000000) (76764691/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2485325297/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (624824187/1250000000) := imul_nn (2485325297/5000000000) (624824187/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (427746457/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17212920377/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15277759079/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15371038431/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (937419/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (941621/524288) := imul_nn (937419/524288) (941621/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1835/1024) (2101/524288) (by norm_num) hx5
  have hc5 : (-6978319/31250000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1077425193/5000000000) := cos_encl2 _ (1835/1024) (isub (-6978319/31250000) (-1077425193/5000000000) (imul_py (-1096982521/5000000000) (-68560857/312500000) pt129.1 hd5.1 (by norm_num)) (imul_px (-19548519/5000000000) (19548519/5000000000) pt129.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2436871873/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9765149757/10000000000) := sin_encl2 _ (1835/1024) (iadd (2436871873/2500000000) (9765149757/10000000000) (imul_nn (1951255891/2000000000) (4878178897/5000000000) pt129.2 hd5.1 (by norm_num)) (imul_nx (-8791963/10000000000) (8791963/10000000000) pt129.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-99865611/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-957638529/10000000000) := imul_px (-99865611/1000000000) (-957638529/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4331887561/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1091777357/2500000000) := imul_nn (4331887561/10000000000) (1091777357/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1611120217/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2031910231/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (245120583/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19738147859/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (65219/32768) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (65501/32768) := imul_nn (65219/32768) (65501/32768) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4085/2048) (141/32768) (by norm_num) hx6
  have hc6 : (-1037947961/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-814661759/2000000000) := cos_encl2 _ (4085/2048) (isub (-1037947961/2500000000) (-814661759/2000000000) (imul_py (-4112569357/10000000000) (-2056265641/5000000000) pt130.1 hd6.1 (by norm_num)) (imul_px (-39222487/10000000000) (39222487/10000000000) pt130.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (142147093/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1141611367/1250000000) := sin_encl2 _ (4085/2048) (iadd (142147093/156250000) (1141611367/1250000000) (imul_nn (36460441/40000000) (4557597319/5000000000) pt130.2 hd6.1 (by norm_num)) (imul_nx (-8848149/5000000000) (8848149/5000000000) pt130.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-21187031/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-412830613/2500000000) := imul_px (-21187031/125000000) (-412830613/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1844049233/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3728488337/10000000000) := imul_nn (1844049233/5000000000) (3728488337/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1441623969/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3650989849/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11648872553/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5866659049/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2266795/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2276693/1048576) := imul_nn (2266795/1048576) (2276693/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4437/2048) (4949/1048576) (by norm_num) hx7
  have hc7 : (-565001363/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785907887/5000000000) := cos_encl2 _ (4437/2048) (isub (-565001363/1000000000) (-2785907887/5000000000) (imul_py (-112218919/200000000) (-2805441727/5000000000) pt131.1 hd7.1 (by norm_num)) (imul_px (-244173/62500000) (244173/62500000) pt131.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8250942501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1660799809/2000000000) := sin_encl2 _ (4437/2048) (iadd (8250942501/10000000000) (1660799809/2000000000) (imul_nn (331096987/400000000) (8277516871/10000000000) pt131.2 hd7.1 (by norm_num)) (imul_nx (-13241087/5000000000) (13241087/5000000000) pt131.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-133469077/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2090000477/10000000000) := imul_px (-133469077/625000000) (-2090000477/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (618989373/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3138617809/10000000000) := imul_nn (618989373/2000000000) (3138617809/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6140367229/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12513958919/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26392691971/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5321050801/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (302777/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (302777/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4741/2048) (647/131072) (by norm_num) hx8
  have hc8 : (-851218169/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6737034547/10000000000) := cos_encl2 _ (4741/2048) (isub (-851218169/1250000000) (-6737034547/10000000000) (imul_py (-6773431211/10000000000) (-423334293/625000000) pt132.1 hd8.1 (by norm_num)) (imul_px (-36314141/10000000000) (36314141/10000000000) pt132.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3661573847/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7390107593/10000000000) := sin_encl2 _ (4741/2048) (iadd (3661573847/5000000000) (7390107593/10000000000) (imul_nn (7356582829/10000000000) (3678336229/5000000000) pt132.2 hd8.1 (by norm_num)) (imul_nx (-6687027/2000000000) (6687027/2000000000) pt132.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-601902383/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2362631173/10000000000) := imul_px (-601902383/2500000000) (-2362631173/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1284088489/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2612798653/10000000000) := imul_nn (1284088489/5000000000) (2612798653/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4936562463/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5075663873/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28960868949/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14609026329/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (39993/16384) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (40167/16384) := imul_nn (39993/16384) (40167/16384) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2505/1024) (87/16384) (by norm_num) hx9
  have hc9 : (-3856304867/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7644467031/10000000000) := cos_encl2 _ (2505/1024) (isub (-3856304867/5000000000) (-7644467031/10000000000) (imul_py (-7678592511/10000000000) (-3839242127/5000000000) pt133.1 hd9.1 (by norm_num)) (imul_px (-34017223/10000000000) (34017223/10000000000) pt133.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1591330437/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (322347981/500000000) := sin_encl2 _ (2505/1024) (iadd (1591330437/2500000000) (322347981/500000000) (imul_nn (256243821/400000000) (6406185843/10000000000) pt133.2 hd9.1 (by norm_num)) (imul_nx (-40773777/10000000000) (40773777/10000000000) pt133.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1285435569/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2526377481/10000000000) := imul_px (-1285435569/5000000000) (-2526377481/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (131477491/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (429797513/2000000000) := imul_nn (131477491/625000000) (429797513/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1825563447/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1524990053/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6212901761/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31367040223/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1341143/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1346857/524288) := imul_nn (1341143/524288) (1346857/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2625/1024) (2857/524288) (by norm_num) hx10
  have hc10 : (-52529459/62500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1043129257/1250000000) := cos_encl2 _ (2625/1024) (isub (-52529459/62500000) (-1043129257/1250000000) (imul_py (-4187467961/5000000000) (-4187405787/5000000000) pt134.1 hd10.1 (by norm_num)) (imul_px (-14888759/5000000000) (14888759/5000000000) pt134.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2709376413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1102021791/2000000000) := sin_encl2 _ (2625/1024) (iadd (2709376413/5000000000) (1102021791/2000000000) (imul_nn (5464390323/10000000000) (2732235729/5000000000) pt134.2 hd10.1 (by norm_num)) (imul_nx (-45637497/10000000000) (45637497/10000000000) pt134.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-265780499/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-326912637/1250000000) := imul_px (-265780499/1000000000) (-326912637/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (849107991/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (348490051/2000000000) := imul_nn (849107991/5000000000) (348490051/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2322224399/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5009649169/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32762724787/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16554745239/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2793107/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2805101/1048576) := imul_nn (2793107/1048576) (2805101/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5467/2048) (5997/1048576) (by norm_num) hx11
  have hc11 : (-8931895459/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1109965867/1250000000) := cos_encl2 _ (5467/2048) (isub (-8931895459/10000000000) (-1109965867/1250000000) (imul_py (-1113235503/1250000000) (-8905738371/10000000000) pt135.1 hd11.1 (by norm_num)) (imul_px (-5202287/2000000000) (5202287/2000000000) pt135.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2248546497/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2299518087/5000000000) := sin_encl2 _ (5467/2048) (iadd (2248546497/5000000000) (2299518087/5000000000) (imul_nn (4441433/9765625) (284256361/625000000) pt135.2 hd11.1 (by norm_num)) (imul_nx (-25467199/5000000000) (25467199/5000000000) pt135.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2693068899/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2652376331/10000000000) := imul_px (-2693068899/10000000000) (-2652376331/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1343282637/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (693331071/5000000000) := imul_nn (1343282637/10000000000) (693331071/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1951379899/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1178636419/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (266453183/78125000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1724807631/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2894673/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2907311/1048576) := imul_nn (2894673/1048576) (2907311/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2833/1024) (6319/1048576) (by norm_num) hx12
  have hc12 : (-1865436183/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4641433911/5000000000) := cos_encl2 _ (2833/1024) (isub (-1865436183/2000000000) (-4641433911/5000000000) (imul_py (-186102177/200000000) (-9304939887/10000000000) pt136.1 hd12.1 (by norm_num)) (imul_px (-4414413/2000000000) (4414413/2000000000) pt136.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (721300161/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3718717473/10000000000) := sin_encl2 _ (2833/1024) (iadd (721300161/2000000000) (3718717473/10000000000) (imul_nn (732515177/2000000000) (3662642393/10000000000) pt136.2 hd12.1 (by norm_num)) (imul_nx (-1401877/250000000) (1401877/250000000) pt136.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1346263413/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-66346157/250000000) := imul_px (-1346263413/5000000000) (-66346157/250000000) hp12 hc12 (by norm_num)
  have hi12 : (1031049771/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1073501913/10000000000) := imul_nn (1031049771/10000000000) (1073501913/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-741146927/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-148286721/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7027411439/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35569654533/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2987829/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3000523/1048576) := imul_nn (2987829/1048576) (3000523/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (731/256) (6347/1048576) (by norm_num) hx13
  have hc13 : (-4805267091/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1197023891/1250000000) := cos_encl2 _ (731/256) (isub (-4805267091/5000000000) (-1197023891/1250000000) (imul_py (-299795329/312500000) (-4796637391/5000000000) pt137.1 hd13.1 (by norm_num)) (imul_px (-8541827/5000000000) (8541827/5000000000) pt137.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (110569513/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (720106821/2500000000) := sin_encl2 _ (731/256) (iadd (110569513/400000000) (720106821/2500000000) (imul_nn (1411153351/5000000000) (2822358407/10000000000) pt137.2 hd13.1 (by norm_num)) (imul_nx (-58068877/10000000000) (58068877/10000000000) pt137.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2665484029/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-41085593/156250000) := imul_px (-2665484029/10000000000) (-41085593/156250000) hp13 hc13 (by norm_num)
  have hi13 : (379509051/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (798887219/10000000000) := imul_nn (379509051/5000000000) (798887219/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-851657739/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1463025697/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35896075297/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4546067719/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (192137/65536) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (192951/65536) := imul_nn (192137/65536) (192951/65536) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6017/2048) (407/65536) (by norm_num) hx14
  have hc14 : (-4902999333/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9780695173/10000000000) := cos_encl2 _ (6017/2048) (isub (-4902999333/5000000000) (-9780695173/10000000000) (imul_py (-9793441349/10000000000) (-979325249/1000000000) pt138.1 hd14.1 (by norm_num)) (imul_px (-12557317/10000000000) (12557317/10000000000) pt138.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1961146107/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2082826051/10000000000) := sin_encl2 _ (6017/2048) (iadd (1961146107/10000000000) (2082826051/10000000000) (imul_nn (1010983291/5000000000) (252750697/1250000000) pt138.2 hd14.1 (by norm_num)) (imul_nx (-2432819/400000000) (2432819/400000000) pt138.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1310382397/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-51743811/200000000) := imul_px (-1310382397/5000000000) (-51743811/200000000) hp14 hc14 (by norm_num)
  have hi14 : (518762581/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (278329489/5000000000) := imul_nn (518762581/10000000000) (278329489/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-24109583/40000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-689155243/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18207418939/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (3692520073/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3154251/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3167925/1048576) := imul_nn (3154251/1048576) (3167925/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3087/1024) (6837/1048576) (by norm_num) hx15
  have hc15 : (-9927788871/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-495553411/500000000) := cos_encl2 _ (3087/1024) (isub (-9927788871/10000000000) (-495553411/500000000) (imul_py (-1239941747/1250000000) (-1983864623/2000000000) pt139.1 hd15.1 (by norm_num)) (imul_px (-1650979/2000000000) (1650979/2000000000) pt139.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (600665233/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (665356743/5000000000) := sin_encl2 _ (3087/1024) (iadd (600665233/5000000000) (665356743/5000000000) (imul_nn (1266008519/10000000000) (1266035433/10000000000) pt139.2 hd15.1 (by norm_num)) (imul_nx (-64678053/10000000000) (64678053/10000000000) pt139.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1281672759/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2532097937/10000000000) := imul_px (-1281672759/5000000000) (-2532097937/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (76729529/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (17179447/500000000) := imul_nn (76729529/2500000000) (17179447/500000000) hp15 hs15 (by norm_num)
  have hS15 : (-2147685317/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8045339881/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (18360877997/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3726878967/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3229795/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3243933/1048576) := imul_nn (3229795/1048576) (3243933/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3161/1024) (7069/1048576) (by norm_num) hx16
  have hc16 : (-9988739317/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4990571873/5000000000) := cos_encl2 _ (3161/1024) (isub (-9988739317/10000000000) (-4990571873/5000000000) (imul_py (-9985054983/10000000000) (-124810351/125000000) pt140.1 hd16.1 (by norm_num)) (imul_px (-1842167/5000000000) (1842167/5000000000) pt140.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (239593293/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (613827979/10000000000) := sin_encl2 _ (3161/1024) (iadd (239593293/5000000000) (613827979/10000000000) (imul_nn (34156317/625000000) (546513493/10000000000) pt140.2 hd16.1 (by norm_num)) (imul_nx (-33657243/5000000000) (33657243/5000000000) pt140.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2497186021/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2468405551/10000000000) := imul_px (-2497186021/10000000000) (-2468405551/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (118506141/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (38364267/2500000000) := imul_nn (118506141/10000000000) (38364267/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-11087927289/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1314218179/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7368052427/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (18711123369/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3300417/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3314623/1048576) := imul_nn (3300417/1048576) (3314623/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1615/512) (7103/1048576) (by norm_num) hx17
  have hc17 : (-500002679/500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1999620611/2000000000) := cos_encl2 _ (1615/512) (isub (-500002679/500000000) (-1999620611/2000000000) (imul_py (-399967721/400000000) (-999896361/1000000000) pt141.1 hd17.1 (by norm_num)) (imul_nx (-172111/2000000000) (172111/2000000000) pt141.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-97386409/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2965093/500000000) := sin_encl2 _ (1615/512) (iadd (-97386409/5000000000) (-2965093/500000000) (imul_py (-127038797/10000000000) (-127035881/10000000000) pt141.2 hd17.1 (by norm_num)) (imul_nx (-67734021/10000000000) (67734021/10000000000) pt141.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-485074139/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1199102883/5000000000) := imul_px (-485074139/2000000000) (-1199102883/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-2952461/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-1778063/1250000000) := imul_px (-2952461/625000000) (-1778063/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (-211145281/156250000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6455975599/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (36793022759/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (18704011117/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (420869/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (422651/131072) := imul_nn (420869/131072) (422651/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3295/1024) (891/131072) (by norm_num) hx18
  have hc18 : (-399046803/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1245699061/1250000000) := cos_encl2 _ (3295/1024) (isub (-399046803/400000000) (-1245699061/1250000000) (imul_py (-1246374559/1250000000) (-9970766091/10000000000) pt142.1 hd18.1 (by norm_num)) (imul_nx (-5173603/10000000000) (5173603/10000000000) pt142.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-828851939/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-693272861/10000000000) := sin_encl2 _ (3295/1024) (iadd (-828851939/10000000000) (-693272861/10000000000) (imul_py (-761071193/10000000000) (-761053607/10000000000) pt142.2 hd18.1 (by norm_num)) (imul_nx (-33890373/5000000000) (33890373/5000000000) pt142.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-146962949/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1161270011/5000000000) := imul_px (-146962949/625000000) (-1161270011/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-48840597/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-161571323/10000000000) := imul_px (-48840597/2500000000) (-161571323/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-991544073/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-761724561/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (36597660371/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (37246450911/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3429655/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3444457/1048576) := imul_nn (3429655/1048576) (3444457/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6713/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-309903871/312500000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2474376147/2500000000) := cos_encl2 _ (6713/2048) (isub (-309903871/312500000) (-2474376147/2500000000) (imul_py (-495366881/500000000) (-247677271/250000000) pt143.1 hd19.1 (by norm_num)) (imul_nx (-2396563/2500000000) (2396563/2500000000) pt143.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-285622099/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1288221839/10000000000) := sin_encl2 _ (6713/2048) (iadd (-285622099/2000000000) (-1288221839/10000000000) (imul_py (-1358183083/10000000000) (-1358149251/10000000000) pt143.2 hd19.1 (by norm_num)) (imul_nx (-17481853/2500000000) (17481853/2500000000) pt143.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-142193747/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2244675231/10000000000) := imul_px (-142193747/625000000) (-2244675231/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-163815623/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-58431691/2000000000) := imul_px (-163815623/5000000000) (-58431691/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-56686891/31250000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17479166451/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (290160233/80000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4619286557/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3489459/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3504461/1048576) := imul_nn (3489459/1048576) (3504461/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3415/1024) (7501/1048576) (by norm_num) hx20
  have hc20 : (-4913685967/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4899813839/5000000000) := cos_encl2 _ (3415/1024) (isub (-4913685967/5000000000) (-4899813839/5000000000) (imul_py (-4906812677/5000000000) (-4906687129/5000000000) pt144.1 hd20.1 (by norm_num)) (imul_nx (-687329/500000000) (687329/500000000) pt144.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1991856743/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1851403817/10000000000) := sin_encl2 _ (3415/1024) (iadd (-1991856743/10000000000) (-1851403817/10000000000) (imul_py (-384330973/2000000000) (-384321139/2000000000) pt144.2 hd20.1 (by norm_num)) (imul_nx (-35100939/5000000000) (35100939/5000000000) pt144.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2197468607/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-270721159/1250000000) := imul_px (-2197468607/10000000000) (-270721159/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-445393/10000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-409169983/10000000000) := imul_px (-445393/10000000) (-409169983/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20337273727/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-19644935723/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (286597089/80000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (36545122473/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3546571/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3562037/1048576) := imul_nn (3546571/1048576) (3562037/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3471/1024) (7733/1048576) (by norm_num) hx21
  have hc21 : (-9712022469/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9675545857/10000000000) := cos_encl2 _ (3471/1024) (isub (-9712022469/10000000000) (-9675545857/10000000000) (imul_py (-969391597/1000000000) (-2423413089/2500000000) pt145.1 hd21.1 (by norm_num)) (imul_nx (-18106499/10000000000) (18106499/10000000000) pt145.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-631671879/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2383640073/10000000000) := sin_encl2 _ (3471/1024) (iadd (-631671879/2500000000) (-2383640073/10000000000) (imul_py (-1227598589/5000000000) (-2455130411/10000000000) pt145.2 hd21.1 (by norm_num)) (imul_nx (-35745169/5000000000) (35745169/5000000000) pt145.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2119338397/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-417282921/2000000000) := imul_px (-2119338397/10000000000) (-417282921/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-551368769/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-64250399/1250000000) := imul_px (-551368769/10000000000) (-64250399/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-5614153031/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2716418791/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (8818316839/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (36031119281/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1800381/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1808195/524288) := imul_nn (1800381/524288) (1808195/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (881/256) (3907/524288) (by norm_num) hx22
  have hc22 : (-4787962257/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-476582069/500000000) := cos_encl2 _ (881/256) (isub (-4787962257/5000000000) (-476582069/500000000) (imul_py (-4776957793/5000000000) (-2388412577/2500000000) pt146.1 hd22.1 (by norm_num)) (imul_nx (-687779/312500000) (687779/312500000) pt146.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-18903857/62500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2882143341/10000000000) := sin_encl2 _ (881/256) (iadd (-18903857/62500000) (-2882143341/10000000000) (imul_py (-1476710617/5000000000) (-2953339227/10000000000) pt146.2 hd22.1 (by norm_num)) (imul_nx (-35597943/5000000000) (35597943/5000000000) pt146.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-2041595411/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-200776211/1000000000) := imul_px (-2041595411/10000000000) (-200776211/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-644850993/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-121419973/2000000000) := imul_px (-644850993/10000000000) (-121419973/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-4899641507/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-11869556219/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (34628416363/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (4428002427/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (57071/16384) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (57313/16384) := imul_nn (57071/16384) (57313/16384) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7149/2048) (121/16384) (by norm_num) hx23
  have hc23 : (-2355492571/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-9371187007/10000000000) := cos_encl2 _ (7149/2048) (isub (-2355492571/2500000000) (-9371187007/10000000000) (imul_py (-375868271/400000000) (-2349112629/2500000000) pt147.1 hd23.1 (by norm_num)) (imul_nx (-25263509/10000000000) (25263509/10000000000) pt147.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-3490201327/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-670262781/2000000000) := sin_encl2 _ (7149/2048) (iadd (-3490201327/10000000000) (-670262781/2000000000) (imul_py (-3420804261/10000000000) (-3420710971/10000000000) pt147.2 hd23.1 (by norm_num)) (imul_nx (-34698533/5000000000) (34698533/5000000000) pt147.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-982309047/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-241279893/1250000000) := imul_px (-982309047/5000000000) (-241279893/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-363878917/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-43143129/625000000) := imul_px (-363878917/5000000000) (-43143129/625000000) hp23 hs23 (by norm_num)
  have hS23 : (-26462825629/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-12834675791/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (33900658529/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (4341716169/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1851061/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1858891/524288) := imul_nn (1851061/524288) (1858891/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3623/1024) (3915/524288) (by norm_num) hx24
  have hc24 : (-9253046633/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2298778587/2500000000) := cos_encl2 _ (3623/1024) (isub (-9253046633/10000000000) (-2298778587/2500000000) (imul_py (-9224209077/10000000000) (-288248497/312500000) pt148.1 hd24.1 (by norm_num)) (imul_nx (-7209389/2500000000) (7209389/2500000000) pt148.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-3930740211/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-3792873223/10000000000) := sin_encl2 _ (3623/1024) (iadd (-3930740211/10000000000) (-3792873223/10000000000) (imul_py (-482732569/1250000000) (-1930876441/5000000000) pt148.2 hd24.1 (by norm_num)) (imul_nx (-68879659/10000000000) (68879659/10000000000) pt148.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1888771407/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-185378671/1000000000) := imul_px (-1888771407/10000000000) (-185378671/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (-200589871/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-15293291/200000000) := imul_px (-200589871/2500000000) (-15293291/200000000) hp24 hs24 (by norm_num)
  have hS24 : (-7087899259/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-6880784573/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (6619659809/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (16984532401/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (1874819/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1882749/524288) := imul_nn (1874819/524288) (1882749/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7339/2048) (3965/524288) (by norm_num) hx25
  have hc25 : (-9071735183/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-70365561/78125000) := cos_encl2 _ (7339/2048) (isub (-9071735183/10000000000) (-70365561/78125000) (imul_py (-1807878549/2000000000) (-4519567123/5000000000) pt149.1 hd25.1 (by norm_num)) (imul_nx (-16171219/5000000000) (16171219/5000000000) pt149.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-4344969981/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2104062191/5000000000) := sin_encl2 _ (7339/2048) (iadd (-4344969981/10000000000) (-2104062191/5000000000) (imul_py (-4276608331/10000000000) (-267280377/625000000) pt149.2 hd25.1 (by norm_num)) (imul_nx (-1367233/200000000) (1367233/200000000) pt149.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1814348551/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-444712203/2500000000) := imul_px (-1814348551/10000000000) (-444712203/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (-434497361/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-207777009/2500000000) := imul_px (-434497361/5000000000) (-207777009/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-30165945587/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-915687097/312500000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (32229304323/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (16568978383/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (3794893/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3811379/1048576) := imul_nn (3794893/1048576) (3811379/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (1857/512) (8243/1048576) (by norm_num) hx26
  have hc26 : (-2220435679/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8808120719/10000000000) := cos_encl2 _ (1857/512) (isub (-2220435679/2500000000) (-8808120719/10000000000) (imul_py (-8845068369/10000000000) (-4422397533/5000000000) pt150.1 hd26.1 (by norm_num)) (imul_nx (-36674347/10000000000) (36674347/10000000000) pt150.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-473480459/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4595595841/10000000000) := sin_encl2 _ (1857/512) (iadd (-473480459/1000000000) (-4595595841/10000000000) (imul_py (-1166318073/2500000000) (-4665128139/10000000000) pt150.2 hd26.1 (by norm_num)) (imul_nx (-34766149/5000000000) (34766149/5000000000) pt150.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1741854241/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1705567689/10000000000) := imul_px (-1741854241/10000000000) (-1705567689/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-928572209/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-35594879/400000000) := imul_px (-928572209/10000000000) (-35594879/400000000) hp26 hs26 (by norm_num)
  have hS26 : (-7976949957/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31007554793/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (15650366057/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (32248084791/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (119979/32768) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (120501/32768) := imul_nn (119979/32768) (120501/32768) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7515/2048) (261/32768) (by norm_num) hx27
  have hc27 : (-4339541529/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-8598573609/10000000000) := cos_encl2 _ (7515/2048) (isub (-4339541529/5000000000) (-8598573609/10000000000) (imul_py (-4319482677/5000000000) (-8638691313/10000000000) pt151.1 hd27.1 (by norm_num)) (imul_nx (-5014713/1250000000) (5014713/1250000000) pt151.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-2552751621/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-155241351/312500000) := sin_encl2 _ (7515/2048) (iadd (-2552751621/5000000000) (-155241351/312500000) (imul_py (-5036693123/10000000000) (-5036533351/10000000000) pt151.2 hd27.1 (by norm_num)) (imul_nx (-68810119/10000000000) (68810119/10000000000) pt151.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1670291491/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-816813487/5000000000) := imul_px (-1670291491/10000000000) (-816813487/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-3930221/40000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-471904239/5000000000) := imul_px (-3930221/40000000) (-471904239/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33578091319/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32641181767/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (947443027/312500000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (31304276313/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (485157/131072) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (487259/131072) := imul_nn (485157/131072) (487259/131072) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7597/2048) (1051/131072) (by norm_num) hx28
  have hc28 : (-4236779079/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2096758209/2500000000) := cos_encl2 _ (7597/2048) (isub (-4236779079/5000000000) (-2096758209/2500000000) (imul_py (-8430431009/10000000000) (-1686031997/2000000000) pt152.1 hd28.1 (by norm_num)) (imul_nx (-43127149/10000000000) (43127149/10000000000) pt152.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-2723029727/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-5310687829/10000000000) := sin_encl2 _ (7597/2048) (iadd (-2723029727/5000000000) (-5310687829/10000000000) (imul_py (-84038439/156250000) (-5378287187/10000000000) pt152.2 hd28.1 (by norm_num)) (imul_nx (-33799679/5000000000) (33799679/5000000000) pt152.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-800676541/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1564501671/10000000000) := imul_px (-800676541/5000000000) (-1564501671/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-102920921/1000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-198129187/2000000000) := imul_px (-102920921/1000000000) (-198129187/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35179444401/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17102841719/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (14644483827/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (15156815189/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (1961063/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1969561/524288) := imul_nn (1961063/524288) (1969561/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7677/2048) (4249/524288) (by norm_num) hx29
  have hc29 : (-8260180969/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-8167463779/10000000000) := cos_encl2 _ (7677/2048) (isub (-8260180969/10000000000) (-8167463779/10000000000) (imul_py (-64171541/78125000) (-131419/160000) pt153.1 hd29.1 (by norm_num)) (imul_nx (-46223721/10000000000) (46223721/10000000000) pt153.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-2885077861/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2818415633/5000000000) := sin_encl2 _ (7677/2048) (iadd (-2885077861/5000000000) (-2818415633/5000000000) (imul_py (-1425896787/2500000000) (-35646249/62500000) pt153.2 hd29.1 (by norm_num)) (imul_nx (-33284287/5000000000) (33284287/5000000000) pt153.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1533878183/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1496840193/10000000000) := imul_px (-1533878183/10000000000) (-1496840193/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-16742059/156250000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-258263637/2500000000) := imul_px (-16742059/156250000) (-258263637/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-4589165323/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35702523631/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (14108737939/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2928057583/1000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (1981031/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1989529/524288) := imul_nn (1981031/524288) (1989529/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7755/2048) (4249/524288) (by norm_num) hx30
  have hc30 : (-8039551599/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-158836787/200000000) := cos_encl2 _ (7755/2048) (isub (-8039551599/10000000000) (-158836787/200000000) (imul_py (-1598165337/2000000000) (-998820533/1250000000) pt154.1 hd30.1 (by norm_num)) (imul_nx (-24362457/5000000000) (24362457/5000000000) pt154.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-60769719/100000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-5947253953/10000000000) := sin_encl2 _ (7755/2048) (iadd (-60769719/100000000) (-5947253953/10000000000) (imul_py (-93940807/156250000) (-1202402841/2000000000) pt154.2 hd30.1 (by norm_num)) (imul_nx (-16190063/2500000000) (16190063/2500000000) pt154.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1467815761/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-286167339/2000000000) := imul_px (-1467815761/10000000000) (-286167339/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-277374771/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-53574171/500000000) := imul_px (-277374771/2500000000) (-53574171/500000000) hp30 hs30 (by norm_num)
  have hS30 : (-7636227669/2000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-18566680163/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (13553988397/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (2820909241/1000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (3999757/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4017139/1048576) := imul_nn (3999757/1048576) (4017139/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (7829/2048) (8691/1048576) (by norm_num) hx31
  have hc31 : (-3910305827/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1928990413/2500000000) := cos_encl2 _ (7829/2048) (isub (-3910305827/5000000000) (-1928990413/2500000000) (imul_py (-7768420071/10000000000) (-1553630647/2000000000) pt155.1 hd31.1 (by norm_num)) (imul_nx (-52191583/10000000000) (52191583/10000000000) pt155.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1590335807/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1246470329/2000000000) := sin_encl2 _ (7829/2048) (iadd (-1590335807/2500000000) (-1246470329/2000000000) (imul_py (-6296955583/10000000000) (-629673929/1000000000) pt155.2 hd31.1 (by norm_num)) (imul_nx (-12877529/2000000000) (12877529/2000000000) pt155.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-351156069/2500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-273472199/2000000000) := imul_px (-351156069/2500000000) (-273472199/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1142531751/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1104447499/10000000000) := imul_px (-1142531751/10000000000) (-1104447499/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-39585762621/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38500721321/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (25965445043/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (27104644911/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp157 rp158 h1 h2
  have hx32 : (1009311/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1013601/262144) := imul_nn (1009311/262144) (1013601/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (3951/1024) (2145/262144) (by norm_num) hx32
  have hc32 : (-3796419311/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-374253557/500000000) := cos_encl2 _ (3951/1024) (isub (-3796419311/5000000000) (-374253557/500000000) (imul_py (-3769540537/5000000000) (-471176793/625000000) pt156.1 hd32.1 (by norm_num)) (imul_nx (-13439387/2500000000) (13439387/2500000000) pt156.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1657871887/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-81348627/125000000) := sin_encl2 _ (3951/1024) (iadd (-1657871887/2500000000) (-81348627/125000000) (imul_py (-6569798823/10000000000) (-1313915777/2000000000) pt156.2 hd32.1 (by norm_num)) (imul_nx (-2467549/400000000) (2467549/400000000) pt156.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-268447583/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1305392181/10000000000) := imul_px (-268447583/2000000000) (-1305392181/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1172293323/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-113497237/1000000000) := imul_px (-1172293323/10000000000) (-113497237/1000000000) hp32 hs32 (by norm_num)
  have hS32 : (-5116000067/1250000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-19903056751/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (619828793/250000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (25969672541/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp160 rp161 h1 h2
  have hx33 : (4073051/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4090277/1048576) := imul_nn (4073051/1048576) (4090277/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (1993/512) (8613/1048576) (by norm_num) hx33
  have hc33 : (-736621677/1000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1450774437/2000000000) := cos_encl2 _ (1993/512) (isub (-736621677/1000000000) (-1450774437/2000000000) (imul_py (-3655083891/5000000000) (-7309921173/10000000000) pt159.1 hd33.1 (by norm_num)) (imul_nx (-14012247/2500000000) (14012247/2500000000) pt159.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-688364057/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-6763318983/10000000000) := sin_encl2 _ (1993/512) (iadd (-688364057/1000000000) (-6763318983/10000000000) (imul_py (-3411797437/5000000000) (-6823364679/10000000000) pt159.2 hd33.1 (by norm_num)) (imul_nx (-469107/78125000) (469107/78125000) pt159.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-10258359/80000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-622803299/5000000000) := imul_px (-10258359/80000000) (-622803299/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-299572267/2500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-580685359/5000000000) := imul_px (-299572267/2500000000) (-580685359/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-42210295411/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-410517201/100000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (5898715663/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (24808301823/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp163 rp164 h1 h2
  have hx34 : (4107761/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4125199/1048576) := imul_nn (4107761/1048576) (4125199/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (1005/256) (8719/1048576) (by norm_num) hx34
  have hc34 : (-7138340947/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-7020645443/10000000000) := cos_encl2 _ (1005/256) (isub (-7138340947/10000000000) (-7020645443/10000000000) (imul_py (-442475973/625000000) (-3539685411/5000000000) pt162.1 hd34.1 (by norm_num)) (imul_nx (-58725379/10000000000) (58725379/10000000000) pt162.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7121377327/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-3501698971/5000000000) := sin_encl2 _ (1005/256) (iadd (-7121377327/10000000000) (-3501698971/5000000000) (imul_py (-441406857/625000000) (-7062265557/10000000000) pt162.2 hd34.1 (by norm_num)) (imul_nx (-11773523/2000000000) (11773523/2000000000) pt162.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-612108153/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-593779021/5000000000) := imul_px (-612108153/5000000000) (-593779021/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1221307067/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-296160147/2500000000) := imul_px (-1221307067/10000000000) (-296160147/2500000000) hp34 hs34 (by norm_num)
  have hS34 : (-43434511717/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-21119639071/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (4474711117/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (4724732247/2000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp166 rp167 h1 h2
  have hx35 : (4141435/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4159109/1048576) := imul_nn (4141435/1048576) (4159109/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4053/1024) (8837/1048576) (by norm_num) hx35
  have hc35 : (-6909790283/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-6786723707/10000000000) := cos_encl2 _ (4053/1024) (isub (-6909790283/10000000000) (-6786723707/10000000000) (imul_py (-6848378597/10000000000) (-6848135393/10000000000) pt165.1 hd35.1 (by norm_num)) (imul_nx (-30705843/5000000000) (30705843/5000000000) pt165.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1836167589/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-7228980513/10000000000) := sin_encl2 _ (4053/1024) (iadd (-1836167589/2500000000) (-7228980513/10000000000) (imul_py (-910869353/1250000000) (-1457339209/2000000000) pt165.2 hd35.1 (by norm_num)) (imul_nx (-14428883/2500000000) (14428883/2500000000) pt165.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-36499029/312500000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-565671417/5000000000) := imul_px (-36499029/312500000) (-565671417/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-38796161/312500000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-602533391/5000000000) := imul_px (-38796161/312500000) (-602533391/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-8920496129/2000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-2710663811/625000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (21132078433/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (22418594453/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp169 rp170 h1 h2
  have hx36 : (65219/16384) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (65501/16384) := imul_nn (65219/16384) (65501/16384) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4085/1024) (141/16384) (by norm_num) hx36
  have hc36 : (-6681876737/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-6552587529/10000000000) := cos_encl2 _ (4085/1024) (isub (-6681876737/10000000000) (-6552587529/10000000000) (imul_py (-3308677329/5000000000) (-827138701/1250000000) pt168.1 hd36.1 (by norm_num)) (imul_nx (-64522079/10000000000) (64522079/10000000000) pt168.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-75543227/100000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-7440147721/10000000000) := sin_encl2 _ (4085/1024) (iadd (-75543227/100000000) (-7440147721/10000000000) (imul_py (-749737403/1000000000) (-7497096391/10000000000) pt168.2 hd36.1 (by norm_num)) (imul_nx (-5694867/1000000000) (5694867/1000000000) pt168.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-1113647053/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-538458011/5000000000) := imul_px (-1113647053/10000000000) (-538458011/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-629527417/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-4776509/39062500) := imul_px (-629527417/5000000000) (-4776509/39062500) hp36 hs36 (by norm_num)
  have hS36 : (-22858063849/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-22223768499/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (19873023599/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (21195808149/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp172 rp173 h1 h2
  have hx37 : (2103183/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2112113/524288) := imul_nn (2103183/524288) (2112113/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8233/2048) (4465/524288) (by norm_num) hx37
  have hc37 : (-6449181303/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-6317843639/10000000000) := cos_encl2 _ (8233/2048) (isub (-6449181303/10000000000) (-6317843639/10000000000) (imul_py (-6383628219/10000000000) (-6383396723/10000000000) pt171.1 hd37.1 (by norm_num)) (imul_nx (-16388271/2500000000) (16388271/2500000000) pt171.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-3875860529/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1528542397/2000000000) := sin_encl2 _ (8233/2048) (iadd (-3875860529/5000000000) (-1528542397/2000000000) (imul_py (-769735609/1000000000) (-7697076953/10000000000) pt171.2 hd37.1 (by norm_num)) (imul_nx (-6795621/1250000000) (6795621/1250000000) pt171.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-530119953/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-1024098837/10000000000) := imul_px (-530119953/5000000000) (-1024098837/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-127437633/1000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-309713761/2500000000) := imul_px (-127437633/1000000000) (-309713761/2500000000) hp37 hs37 (by norm_num)
  have hS37 : (-11694091901/2500000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-9094327167/2000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (18598647269/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (3991390621/2000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have e1 := imul_nx (1127909717/500000000) (11694091901/5000000000) hM hS37 (by norm_num)
  have e2 := imul_nn (206619347/100000000) (695764869/312500000) hT hI37 (by norm_num)
  have e3 := icmul (-19614438261/5000000000) (-37891656969/10000000000) (((37:ℕ)):ℝ) (by positivity) hr37 (by norm_num)
  have hPR : (1995626259/5000000000) ≤ PRe 37 σ t ∧ PRe 37 σ t ≤ (7761002641/10000000000) := iadd (1995626259/5000000000) (7761002641/10000000000) (iadd (540251613/125000000) (4565265961/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-52184885109/10000000000) (-10103229087/2000000000) hT hS37 (by norm_num)
  have f2 := imul_py (-9978476553/10000000000) (-2306668167/2500000000) hM hI37 (by norm_num)
  have f3 := icmul (-4715192421/1000000000) (-11459409157/2500000000) (((37:ℕ)):ℝ) (by positivity) hi37 (by norm_num)
  have hPI : (2879424187/10000000000) ≤ PIm 37 σ t ∧ PIm 37 σ t ≤ (206695479/312500000) := isub (2879424187/10000000000) (206695479/312500000) (isub (-42958212441/10000000000) (-20268834441/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1995626259/5000000000)^2 ≤ PRe 37 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2879424187/10000000000)^2 ≤ PIm 37 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 37 σ t (1/2) (129/256) (357/320) (172385/1048576) (1995626259/5000000000) (2879424187/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp37.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (711/640) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨22, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (711/640) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp90 rp91 h1 h2
  have hx2 : (100883/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100883/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (395/512) (237/131072) (by norm_num) hx2
  have hc2 : (7156147273/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3590686037/5000000000) := cos_encl2 _ (395/512) (isub (7156147273/10000000000) (3590686037/5000000000) (imul_nn (7168753813/10000000000) (3584382767/5000000000) pt126.1 hd2.1 (by norm_num)) (imul_px (-630327/500000000) (630327/500000000) pt126.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6959027479/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3492481761/5000000000) := sin_encl2 _ (395/512) (iadd (6959027479/10000000000) (3492481761/5000000000) (imul_nn (6971989801/10000000000) (17430003/25000000) pt126.2 hd2.1 (by norm_num)) (imul_px (-6481161/5000000000) (6481161/5000000000) pt126.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5032831357/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2532133661/5000000000) := imul_nn (5032831357/10000000000) (2532133661/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4894199403/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4925761003/10000000000) := imul_nn (4894199403/10000000000) (4925761003/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15032831357/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7532133661/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4894199403/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4925761003/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3 : (39993/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (40167/32768) := imul_nn (39993/32768) (40167/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2505/2048) (87/32768) (by norm_num) hx3
  have hc3 : (338193631/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3431872181/10000000000) := cos_encl2 _ (2505/2048) (isub (338193631/1000000000) (3431872181/10000000000) (imul_nn (3406898241/10000000000) (13627641/40000000) pt127.1 hd3.1 (by norm_num)) (imul_px (-24961931/10000000000) (24961931/10000000000) pt127.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4696337289/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9410798611/10000000000) := sin_encl2 _ (2505/2048) (iadd (4696337289/5000000000) (9410798611/10000000000) (imul_nn (376068801/400000000) (2350438291/2500000000) pt127.2 hd3.1 (by norm_num)) (imul_px (-9045447/10000000000) (9045447/10000000000) pt127.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (24198431/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1972907943/10000000000) := imul_nn (24198431/125000000) (1972907943/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5376517281/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (676257679/1250000000) := imul_nn (5376517281/10000000000) (676257679/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (16968705837/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3407435053/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2567679171/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2067164487/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4 : (1614897/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1621967/1048576) := imul_nn (1614897/1048576) (1621967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3161/2048) (3535/1048576) (by norm_num) hx4
  have hc4 : (59914389/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (307058689/10000000000) := cos_encl2 _ (3161/2048) (isub (59914389/2500000000) (307058689/10000000000) (imul_nn (54671469/2000000000) (2733589/100000000) pt128.1 hd4.1 (by norm_num)) (imul_px (-33699789/10000000000) (33699789/10000000000) pt128.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4997642341/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997184607/10000000000) := sin_encl2 _ (3161/2048) (iadd (4997642341/5000000000) (9997184607/10000000000) (imul_nn (9996206241/10000000000) (1249532881/1250000000) pt128.2 hd4.1 (by norm_num)) (imul_px (-921559/10000000000) (921559/10000000000) pt128.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (23707591/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1908753/125000000) := imul_nn (23707591/2000000000) (1908753/125000000) hp4 hc4 (by norm_num)
  have hi4 : (4943806597/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2485799203/5000000000) := imul_nn (4943806597/10000000000) (2485799203/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1067952737/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3437975101/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15214523281/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15307420841/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp96 rp97 h1 h2
  have hx5 : (937419/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (941621/524288) := imul_nn (937419/524288) (941621/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1835/1024) (2101/524288) (by norm_num) hx5
  have hc5 : (-6978319/31250000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1077425193/5000000000) := cos_encl2 _ (1835/1024) (isub (-6978319/31250000) (-1077425193/5000000000) (imul_py (-1096982521/5000000000) (-68560857/312500000) pt129.1 hd5.1 (by norm_num)) (imul_px (-19548519/5000000000) (19548519/5000000000) pt129.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2436871873/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9765149757/10000000000) := sin_encl2 _ (1835/1024) (iadd (2436871873/2500000000) (9765149757/10000000000) (imul_nn (1951255891/2000000000) (4878178897/5000000000) pt129.2 hd5.1 (by norm_num)) (imul_nx (-8791963/10000000000) (8791963/10000000000) pt129.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-992397307/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-190327391/2000000000) := imul_px (-992397307/10000000000) (-190327391/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4304739383/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4339739771/10000000000) := imul_nn (4304739383/10000000000) (4339739771/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3218969297/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (324764771/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2439907833/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4911790153/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6 : (65219/32768) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (65501/32768) := imul_nn (65219/32768) (65501/32768) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4085/2048) (141/32768) (by norm_num) hx6
  have hc6 : (-1037947961/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-814661759/2000000000) := cos_encl2 _ (4085/2048) (isub (-1037947961/2500000000) (-814661759/2000000000) (imul_py (-4112569357/10000000000) (-2056265641/5000000000) pt130.1 hd6.1 (by norm_num)) (imul_px (-39222487/10000000000) (39222487/10000000000) pt130.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (142147093/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1141611367/1250000000) := sin_encl2 _ (4085/2048) (iadd (142147093/156250000) (1141611367/1250000000) (imul_nn (36460441/40000000) (4557597319/5000000000) pt130.2 hd6.1 (by norm_num)) (imul_nx (-8848149/5000000000) (8848149/5000000000) pt130.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-841570389/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1639805069/10000000000) := imul_px (-841570389/5000000000) (-1639805069/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (36623753/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (740496717/2000000000) := imul_nn (36623753/100000000) (740496717/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (14411705707/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14598433481/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5795409491/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23349644197/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp100 rp101 h1 h2
  have hx7 : (2266795/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2276693/1048576) := imul_nn (2266795/1048576) (2276693/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4437/2048) (4949/1048576) (by norm_num) hx7
  have hc7 : (-565001363/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785907887/5000000000) := cos_encl2 _ (4437/2048) (isub (-565001363/1000000000) (-2785907887/5000000000) (imul_py (-112218919/200000000) (-2805441727/5000000000) pt131.1 hd7.1 (by norm_num)) (imul_px (-244173/62500000) (244173/62500000) pt131.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8250942501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1660799809/2000000000) := sin_encl2 _ (4437/2048) (iadd (8250942501/10000000000) (1660799809/2000000000) (imul_nn (331096987/400000000) (8277516871/10000000000) pt131.2 hd7.1 (by norm_num)) (imul_nx (-13241087/5000000000) (13241087/5000000000) pt131.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2119334351/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2074174293/10000000000) := imul_px (-2119334351/10000000000) (-2074174293/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (307151089/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (389356371/1250000000) := imul_nn (307151089/1000000000) (389356371/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (3073092839/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3131064797/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13126574427/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5292899033/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp102 rp103 h1 h2
  have hx8 : (302777/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (302777/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4741/2048) (647/131072) (by norm_num) hx8
  have hc8 : (-851218169/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6737034547/10000000000) := cos_encl2 _ (4741/2048) (isub (-851218169/1250000000) (-6737034547/10000000000) (imul_py (-6773431211/10000000000) (-423334293/625000000) pt132.1 hd8.1 (by norm_num)) (imul_px (-36314141/10000000000) (36314141/10000000000) pt132.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3661573847/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7390107593/10000000000) := sin_encl2 _ (4741/2048) (iadd (3661573847/5000000000) (7390107593/10000000000) (imul_nn (7356582829/10000000000) (3678336229/5000000000) pt132.2 hd8.1 (by norm_num)) (imul_nx (-6687027/2000000000) (6687027/2000000000) pt132.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2388132377/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2343517387/10000000000) := imul_px (-2388132377/10000000000) (-2343517387/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2547400319/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2591661553/10000000000) := imul_nn (2547400319/10000000000) (2591661553/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9904238979/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10180741801/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28800549173/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14528078359/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp104 rp105 h1 h2
  have hx9 : (39993/16384) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (40167/16384) := imul_nn (39993/16384) (40167/16384) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2505/1024) (87/16384) (by norm_num) hx9
  have hc9 : (-3856304867/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7644467031/10000000000) := cos_encl2 _ (2505/1024) (isub (-3856304867/5000000000) (-7644467031/10000000000) (imul_py (-7678592511/10000000000) (-3839242127/5000000000) pt133.1 hd9.1 (by norm_num)) (imul_px (-34017223/10000000000) (34017223/10000000000) pt133.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1591330437/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (322347981/500000000) := sin_encl2 _ (2505/1024) (iadd (1591330437/2500000000) (322347981/500000000) (imul_nn (256243821/400000000) (6406185843/10000000000) pt133.2 hd9.1 (by norm_num)) (imul_nx (-40773777/10000000000) (40773777/10000000000) pt133.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-637224971/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2504786707/10000000000) := imul_px (-637224971/2500000000) (-2504786707/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2085661857/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (85224873/400000000) := imul_nn (2085661857/10000000000) (85224873/400000000) hp9 hs9 (by norm_num)
  have hS9 : (1471067819/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3837977547/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3088621103/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31186778543/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp106 rp107 h1 h2
  have hx10 : (1341143/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1346857/524288) := imul_nn (1341143/524288) (1346857/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2625/1024) (2857/524288) (by norm_num) hx10
  have hc10 : (-52529459/62500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1043129257/1250000000) := cos_encl2 _ (2625/1024) (isub (-52529459/62500000) (-1043129257/1250000000) (imul_py (-4187467961/5000000000) (-4187405787/5000000000) pt134.1 hd10.1 (by norm_num)) (imul_px (-14888759/5000000000) (14888759/5000000000) pt134.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2709376413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1102021791/2000000000) := sin_encl2 _ (2625/1024) (iadd (2709376413/5000000000) (1102021791/2000000000) (imul_nn (5464390323/10000000000) (2732235729/5000000000) pt134.2 hd10.1 (by norm_num)) (imul_nx (-45637497/10000000000) (45637497/10000000000) pt134.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2634006887/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-20735063/80000000) := imul_px (-2634006887/10000000000) (-20735063/80000000) hp10 hc10 (by norm_num)
  have hi10 : (1683009627/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1726848279/10000000000) := imul_nn (1683009627/10000000000) (1726848279/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (295083263/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5084072219/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32569220657/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16456813411/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11 : (2793107/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2805101/1048576) := imul_nn (2793107/1048576) (2805101/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5467/2048) (5997/1048576) (by norm_num) hx11
  have hc11 : (-8931895459/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1109965867/1250000000) := cos_encl2 _ (5467/2048) (isub (-8931895459/10000000000) (-1109965867/1250000000) (imul_py (-1113235503/1250000000) (-8905738371/10000000000) pt135.1 hd11.1 (by norm_num)) (imul_px (-5202287/2000000000) (5202287/2000000000) pt135.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2248546497/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2299518087/5000000000) := sin_encl2 _ (5467/2048) (iadd (2248546497/5000000000) (2299518087/5000000000) (imul_nn (4441433/9765625) (284256361/625000000) pt135.2 hd11.1 (by norm_num)) (imul_nx (-25467199/5000000000) (25467199/5000000000) pt135.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1333980871/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2627647639/10000000000) := imul_px (-1333980871/5000000000) (-2627647639/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (266151783/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (686867229/5000000000) := imul_nn (266151783/2000000000) (686867229/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1026685233/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (122821229/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8474994893/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (26787001/7812500) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp110 rp111 h1 h2
  have hx12 : (2894673/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2907311/1048576) := imul_nn (2894673/1048576) (2907311/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2833/1024) (6319/1048576) (by norm_num) hx12
  have hc12 : (-1865436183/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4641433911/5000000000) := cos_encl2 _ (2833/1024) (isub (-1865436183/2000000000) (-4641433911/5000000000) (imul_py (-186102177/200000000) (-9304939887/10000000000) pt136.1 hd12.1 (by norm_num)) (imul_px (-4414413/2000000000) (4414413/2000000000) pt136.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (721300161/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3718717473/10000000000) := sin_encl2 _ (2833/1024) (iadd (721300161/2000000000) (3718717473/10000000000) (imul_nn (732515177/2000000000) (3662642393/10000000000) pt136.2 hd12.1 (by norm_num)) (imul_nx (-1401877/250000000) (1401877/250000000) pt136.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1333258787/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-262821069/1000000000) := imul_px (-1333258787/5000000000) (-262821069/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (20421801/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1063132107/10000000000) := imul_nn (20421801/200000000) (1063132107/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-153286777/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-17178611/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17460534811/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35350493387/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp112 rp113 h1 h2
  have hx13 : (2987829/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3000523/1048576) := imul_nn (2987829/1048576) (3000523/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (731/256) (6347/1048576) (by norm_num) hx13
  have hc13 : (-4805267091/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1197023891/1250000000) := cos_encl2 _ (731/256) (isub (-4805267091/5000000000) (-1197023891/1250000000) (imul_py (-299795329/312500000) (-4796637391/5000000000) pt137.1 hd13.1 (by norm_num)) (imul_px (-8541827/5000000000) (8541827/5000000000) pt137.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (110569513/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (720106821/2500000000) := sin_encl2 _ (731/256) (iadd (110569513/400000000) (720106821/2500000000) (imul_nn (1411153351/5000000000) (2822358407/10000000000) pt137.2 hd13.1 (by norm_num)) (imul_nx (-58068877/10000000000) (58068877/10000000000) pt137.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2638910903/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2603264059/10000000000) := imul_px (-2638910903/10000000000) (-2603264059/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (751451269/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (395461419/5000000000) := imul_nn (751451269/10000000000) (395461419/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3252058011/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2775050169/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35672520891/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1445656649/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp114 rp115 h1 h2
  have hx14 : (192137/65536) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (192951/65536) := imul_nn (192137/65536) (192951/65536) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6017/2048) (407/65536) (by norm_num) hx14
  have hc14 : (-4902999333/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9780695173/10000000000) := cos_encl2 _ (6017/2048) (isub (-4902999333/5000000000) (-9780695173/10000000000) (imul_py (-9793441349/10000000000) (-979325249/1000000000) pt138.1 hd14.1 (by norm_num)) (imul_px (-12557317/10000000000) (12557317/10000000000) pt138.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1961146107/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2082826051/10000000000) := sin_encl2 _ (6017/2048) (iadd (1961146107/10000000000) (2082826051/10000000000) (imul_nn (1010983291/5000000000) (252750697/1250000000) pt138.2 hd14.1 (by norm_num)) (imul_nx (-2432819/400000000) (2432819/400000000) pt138.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-648471689/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2560656449/10000000000) := imul_px (-648471689/2500000000) (-2560656449/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (513442177/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (110189999/2000000000) := imul_nn (513442177/10000000000) (110189999/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5845944767/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2667853309/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (9046490767/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1834618311/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp116 rp117 h1 h2
  have hx15 : (3154251/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3167925/1048576) := imul_nn (3154251/1048576) (3167925/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3087/1024) (6837/1048576) (by norm_num) hx15
  have hc15 : (-9927788871/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-495553411/500000000) := cos_encl2 _ (3087/1024) (isub (-9927788871/10000000000) (-495553411/500000000) (imul_py (-1239941747/1250000000) (-1983864623/2000000000) pt139.1 hd15.1 (by norm_num)) (imul_px (-1650979/2000000000) (1650979/2000000000) pt139.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (600665233/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (665356743/5000000000) := sin_encl2 _ (3087/1024) (iadd (600665233/5000000000) (665356743/5000000000) (imul_nn (1266008519/10000000000) (1266035433/10000000000) pt139.2 hd15.1 (by norm_num)) (imul_nx (-64678053/10000000000) (64678053/10000000000) pt139.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2536372719/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2505453533/10000000000) := imul_px (-2536372719/10000000000) (-2505453533/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (151844261/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (169986763/5000000000) := imul_nn (151844261/5000000000) (169986763/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4191158743/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7841160151/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3648965159/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (18516169873/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16 : (3229795/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3243933/1048576) := imul_nn (3229795/1048576) (3243933/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3161/1024) (7069/1048576) (by norm_num) hx16
  have hc16 : (-9988739317/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4990571873/5000000000) := cos_encl2 _ (3161/1024) (isub (-9988739317/10000000000) (-4990571873/5000000000) (imul_py (-9985054983/10000000000) (-124810351/125000000) pt140.1 hd16.1 (by norm_num)) (imul_px (-1842167/5000000000) (1842167/5000000000) pt140.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (239593293/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (613827979/10000000000) := sin_encl2 _ (3161/1024) (iadd (239593293/5000000000) (613827979/10000000000) (imul_nn (34156317/625000000) (546513493/10000000000) pt140.2 hd16.1 (by norm_num)) (imul_nx (-33657243/5000000000) (33657243/5000000000) pt140.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1235143483/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2441815489/10000000000) := imul_px (-1235143483/5000000000) (-2441815489/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (117229573/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (37951017/2500000000) := imul_nn (117229573/10000000000) (37951017/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-2713151113/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-257074391/250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (36606881163/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (18592071907/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp120 rp121 h1 h2
  have hx17 : (3300417/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3314623/1048576) := imul_nn (3300417/1048576) (3314623/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1615/512) (7103/1048576) (by norm_num) hx17
  have hc17 : (-500002679/500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1999620611/2000000000) := cos_encl2 _ (1615/512) (isub (-500002679/500000000) (-1999620611/2000000000) (imul_py (-399967721/400000000) (-999896361/1000000000) pt141.1 hd17.1 (by norm_num)) (imul_nx (-172111/2000000000) (172111/2000000000) pt141.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-97386409/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2965093/500000000) := sin_encl2 _ (1615/512) (iadd (-97386409/5000000000) (-2965093/500000000) (imul_py (-127038797/10000000000) (-127035881/10000000000) pt141.2 hd17.1 (by norm_num)) (imul_nx (-67734021/10000000000) (67734021/10000000000) pt141.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-599669153/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-592952671/2500000000) := imul_px (-599669153/2500000000) (-592952671/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-934389/200000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-14067947/10000000000) := imul_px (-934389/200000000) (-14067947/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-1656410133/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3163696581/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (36560161713/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (37170075867/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp122 rp123 h1 h2
  have hx18 : (420869/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (422651/131072) := imul_nn (420869/131072) (422651/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3295/1024) (891/131072) (by norm_num) hx18
  have hc18 : (-399046803/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1245699061/1250000000) := cos_encl2 _ (3295/1024) (isub (-399046803/400000000) (-1245699061/1250000000) (imul_py (-1246374559/1250000000) (-9970766091/10000000000) pt142.1 hd18.1 (by norm_num)) (imul_nx (-5173603/10000000000) (5173603/10000000000) pt142.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-828851939/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-693272861/10000000000) := sin_encl2 _ (3295/1024) (iadd (-828851939/10000000000) (-693272861/10000000000) (imul_py (-761071193/10000000000) (-761053607/10000000000) pt142.2 hd18.1 (by norm_num)) (imul_nx (-33890373/5000000000) (33890373/5000000000) pt142.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-465001633/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2296464803/10000000000) := imul_px (-465001633/2000000000) (-2296464803/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-96584537/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-159757357/10000000000) := imul_px (-96584537/5000000000) (-159757357/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-15576289229/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-14951251127/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (36366992639/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3701031851/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp124 rp125 h1 h2
  have hx19 : (3429655/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3444457/1048576) := imul_nn (3429655/1048576) (3444457/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6713/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-309903871/312500000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2474376147/2500000000) := cos_encl2 _ (6713/2048) (isub (-309903871/312500000) (-2474376147/2500000000) (imul_py (-495366881/500000000) (-247677271/250000000) pt143.1 hd19.1 (by norm_num)) (imul_nx (-2396563/2500000000) (2396563/2500000000) pt143.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-285622099/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1288221839/10000000000) := sin_encl2 _ (6713/2048) (iadd (-285622099/2000000000) (-1288221839/10000000000) (imul_py (-1358183083/10000000000) (-1358149251/10000000000) pt143.2 hd19.1 (by norm_num)) (imul_nx (-17481853/2500000000) (17481853/2500000000) pt143.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2249082327/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-554751323/2500000000) := imul_px (-2249082327/10000000000) (-554751323/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-64776903/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-288817353/10000000000) := imul_px (-64776903/2000000000) (-288817353/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-4456342889/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17170256419/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (9010777031/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (36721501157/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp174 rp175 h1 h2
  have hx20 : (3489459/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3504461/1048576) := imul_nn (3489459/1048576) (3504461/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3415/1024) (7501/1048576) (by norm_num) hx20
  have hc20 : (-4913685967/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4899813839/5000000000) := cos_encl2 _ (3415/1024) (isub (-4913685967/5000000000) (-4899813839/5000000000) (imul_py (-4906812677/5000000000) (-4906687129/5000000000) pt144.1 hd20.1 (by norm_num)) (imul_nx (-687329/500000000) (687329/500000000) pt144.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1991856743/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1851403817/10000000000) := sin_encl2 _ (3415/1024) (iadd (-1991856743/10000000000) (-1851403817/10000000000) (imul_py (-384330973/2000000000) (-384321139/2000000000) pt144.2 hd20.1 (by norm_num)) (imul_nx (-35100939/5000000000) (35100939/5000000000) pt144.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-542975957/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1070286403/5000000000) := imul_px (-542975957/2500000000) (-1070286403/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-440211413/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-404409717/10000000000) := imul_px (-440211413/10000000000) (-404409717/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2499659423/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-772433169/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (35602896711/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (453963643/125000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp176 rp177 h1 h2
  have hx21 : (3546571/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3562037/1048576) := imul_nn (3546571/1048576) (3562037/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3471/1024) (7733/1048576) (by norm_num) hx21
  have hc21 : (-9712022469/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9675545857/10000000000) := cos_encl2 _ (3471/1024) (isub (-9712022469/10000000000) (-9675545857/10000000000) (imul_py (-969391597/1000000000) (-2423413089/2500000000) pt145.1 hd21.1 (by norm_num)) (imul_nx (-18106499/10000000000) (18106499/10000000000) pt145.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-631671879/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2383640073/10000000000) := sin_encl2 _ (3471/1024) (iadd (-631671879/2500000000) (-2383640073/10000000000) (imul_py (-1227598589/5000000000) (-2455130411/10000000000) pt145.2 hd21.1 (by norm_num)) (imul_nx (-35745169/5000000000) (35745169/5000000000) pt145.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2094283241/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-8246993/40000000) := imul_px (-2094283241/10000000000) (-8246993/40000000) hp21 hc21 (by norm_num)
  have hi21 : (-681063/12500000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-507926459/10000000000) := imul_px (-681063/12500000) (-507926459/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-176732469/80000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-854903099/400000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (35058046311/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (35809164981/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp178 rp179 h1 h2
  have hx22 : (1800381/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1808195/524288) := imul_nn (1800381/524288) (1808195/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (881/256) (3907/524288) (by norm_num) hx22
  have hc22 : (-4787962257/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-476582069/500000000) := cos_encl2 _ (881/256) (isub (-4787962257/5000000000) (-476582069/500000000) (imul_py (-4776957793/5000000000) (-2388412577/2500000000) pt146.1 hd22.1 (by norm_num)) (imul_nx (-687779/312500000) (687779/312500000) pt146.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-18903857/62500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2882143341/10000000000) := sin_encl2 _ (881/256) (iadd (-18903857/62500000) (-2882143341/10000000000) (imul_py (-1476710617/5000000000) (-2953339227/10000000000) pt146.2 hd22.1 (by norm_num)) (imul_nx (-35597943/5000000000) (35597943/5000000000) pt146.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-504273211/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-12397909/62500000) := imul_px (-504273211/2500000000) (-12397909/62500000) hp22 hc22 (by norm_num)
  have hi22 : (-6371117/100000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-749767/12500000) := imul_px (-6371117/100000000) (-749767/12500000) hp22 hs22 (by norm_num)
  have hS22 : (-24108651469/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-4671248583/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (34420934611/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (35209351381/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (11495650809/10000000000) (2392030263/2000000000) hM hS22 (by norm_num)
  have e2 := imul_nn (9559876761/2500000000) (7856086527/2000000000) hT hI22 (by norm_num)
  have e3 := icmul (-5547005321/1250000000) (-136376999/31250000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (1071823057/2000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (759994427/1000000000) := iadd (1071823057/2000000000) (759994427/1000000000) (iadd (49735157853/10000000000) (1024811679/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3362026787/1250000000) (-25947326113/10000000000) hT hS22 (by norm_num)
  have f2 := imul_py (-8733569581/5000000000) (-16941553753/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-70082287/50000000) (-8247437/6250000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (3241238657/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (5536270449/10000000000) := isub (3241238657/10000000000) (5536270449/10000000000) (isub (-9954660543/10000000000) (-8480186951/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1071823057/2000000000)^2 ≤ PRe 22 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3241238657/10000000000)^2 ≤ PIm 22 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 22 σ t (129/256) (65/128) (357/320) (883497/4194304) (1071823057/2000000000) (3241238657/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (177/160) ≤ t) (h4 : t ≤ (711/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (711/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp180 rp181 h1 h2
  have hx2 : (804041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (807735/1048576) := imul_nn (804041/1048576) (807735/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (787/1024) (1847/1048576) (by norm_num) hx2
  have hc2 : (7176905679/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1440280843/2000000000) := cos_encl2 _ (787/1024) (isub (7176905679/10000000000) (1440280843/2000000000) (imul_nn (718914937/1000000000) (1797290131/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12243691/10000000000) (12243691/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (867286879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6963632317/10000000000) := sin_encl2 _ (787/1024) (iadd (867286879/1250000000) (6963632317/10000000000) (imul_nn (3475479141/5000000000) (6950969067/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-50653/40000000) (50653/40000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5033782697/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5064662161/10000000000) := imul_nn (5033782697/10000000000) (5064662161/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4866424479/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2448720003/5000000000) := imul_nn (4866424479/10000000000) (2448720003/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15033782697/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15064662161/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4866424479/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2448720003/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp182 rp183 h1 h2
  have hx3 : (1274079/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1279777/1048576) := imul_nn (1274079/1048576) (1279777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1247/1024) (2849/1048576) (by norm_num) hx3
  have hc3 : (3431851151/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (348285321/1000000000) := cos_encl2 _ (1247/1024) (isub (3431851151/10000000000) (348285321/1000000000) (imul_nn (3457345799/10000000000) (1728679281/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3186831/1250000000) (3186831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4686945231/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (939271251/1000000000) := sin_encl2 _ (1247/1024) (iadd (4686945231/5000000000) (939271251/1000000000) (imul_nn (1172910521/1250000000) (2345829701/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4696853/5000000000) (4696853/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1956034239/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (124602623/625000000) := imul_nn (1956034239/10000000000) (124602623/625000000) hp3 hc3 (by norm_num)
  have hi3 : (667848411/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2688270897/5000000000) := imul_nn (667848411/1250000000) (2688270897/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2123727117/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17058304129/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10209211767/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (51369909/50000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp184 rp185 h1 h2
  have hx4 : (803815/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (807449/524288) := imul_nn (803815/524288) (807449/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3147/2048) (1817/524288) (by norm_num) hx4
  have hc4 : (76761867/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376322099/10000000000) := cos_encl2 _ (3147/2048) (isub (76761867/2500000000) (376322099/10000000000) (imul_nn (341683757/10000000000) (34168581/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34636289/10000000000) (34636289/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9992916651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9995345001/10000000000) := sin_encl2 _ (3147/2048) (iadd (9992916651/10000000000) (9995345001/10000000000) (imul_nn (624631301/625000000) (2498540209/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-236833/2000000000) (236833/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (151049743/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (23266781/1250000000) := imul_nn (151049743/10000000000) (23266781/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4915941839/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4943839411/10000000000) := imul_nn (4915941839/10000000000) (4943839411/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17140866679/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17244438377/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7562576803/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15217821211/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp186 rp187 h1 h2
  have hx5 : (1866857/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1874839/1048576) := imul_nn (1866857/1048576) (1874839/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1827/1024) (3991/1048576) (by norm_num) hx5
  have hc5 : (-430975047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2080464061/10000000000) := cos_encl2 _ (1827/1024) (isub (-430975047/2000000000) (-2080464061/10000000000) (imul_py (-1058838659/5000000000) (-1058830989/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37197917/10000000000) (37197917/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (244126733/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1956252071/2000000000) := sin_encl2 _ (1827/1024) (iadd (244126733/250000000) (1956252071/2000000000) (imul_nn (4886564721/5000000000) (9773200233/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4030061/5000000000) (4030061/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-237912143/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-913027867/10000000000) := imul_px (-237912143/2500000000) (-913027867/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2142738389/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2159828629/5000000000) := imul_nn (2142738389/5000000000) (2159828629/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16189218107/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1633141051/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1213164399/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19537478469/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp188 rp189 h1 h2
  have hx6 : (2078407/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2087225/1048576) := imul_nn (2078407/1048576) (2087225/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1017/512) (4409/1048576) (by norm_num) hx6
  have hc6 : (-4075234639/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3998260287/10000000000) := cos_encl2 _ (1017/512) (isub (-4075234639/10000000000) (-3998260287/10000000000) (imul_py (-2018382653/5000000000) (-201836481/500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38469333/10000000000) (38469333/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9131963287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1833198269/2000000000) := sin_encl2 _ (1017/512) (iadd (9131963287/10000000000) (1833198269/2000000000) (imul_nn (9148936877/10000000000) (1829803551/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1697359/1000000000) (1697359/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-820290789/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1278693/8000000) := imul_px (-820290789/5000000000) (-1278693/8000000) hp6 hc6 (by norm_num)
  have hi6 : (3650643247/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (737997091/2000000000) := imul_nn (3650643247/10000000000) (737997091/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (14548636529/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (736652213/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23061273631/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5806865981/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp190 rp191 h1 h2
  have hx7 : (1128615/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1133401/524288) := imul_nn (1128615/524288) (1133401/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2209/1024) (2393/524288) (by norm_num) hx7
  have hc7 : (-1392982283/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5495837663/10000000000) := cos_encl2 _ (2209/1024) (isub (-1392982283/2500000000) (-5495837663/10000000000) (imul_py (-276695611/500000000) (-221354183/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2376057/625000000) (2376057/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1660773893/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8354472937/10000000000) := sin_encl2 _ (2209/1024) (iadd (1660773893/2000000000) (8354472937/10000000000) (imul_nn (416456391/500000000) (4164607291/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5051671/2000000000) (5051671/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2074218153/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-406079619/2000000000) := imul_px (-2074218153/10000000000) (-406079619/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3067805451/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (311005381/1000000000) := imul_nn (3067805451/10000000000) (311005381/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1559302297/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2540529233/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13064539541/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13168758867/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp192 rp193 h1 h2
  have hx8 : (2411957/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2422347/1048576) := imul_nn (2411957/1048576) (2422347/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4721/2048) (5195/1048576) (by norm_num) hx8
  have hc8 : (-6738040281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6664411211/10000000000) := cos_encl2 _ (4721/2048) (isub (-6738040281/10000000000) (-6664411211/10000000000) (imul_py (-1675316717/2500000000) (-418824039/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36773413/10000000000) (36773413/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (230911749/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7455667747/10000000000) := sin_encl2 _ (4721/2048) (iadd (230911749/312500000) (7455667747/10000000000) (imul_nn (742237631/1000000000) (1484493481/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16600171/5000000000) (16600171/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2343869247/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-574875129/2500000000) := imul_px (-2343869247/10000000000) (-574875129/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2549574661/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2593500427/10000000000) := imul_nn (2549574661/10000000000) (2593500427/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10130549129/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10403145649/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28678653743/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28931018161/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp194 rp195 h1 h2
  have hx9 : (159297/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159999/65536) := imul_nn (159297/65536) (159999/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4989/2048) (351/65536) (by norm_num) hx9
  have hc9 : (-7647231921/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7577662021/10000000000) := cos_encl2 _ (4989/2048) (isub (-7647231921/10000000000) (-7577662021/10000000000) (imul_py (-7612501563/10000000000) (-7612392379/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17365179/5000000000) (17365179/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6443718943/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631338639/2500000000) := sin_encl2 _ (4989/2048) (iadd (6443718943/10000000000) (1631338639/2500000000) (imul_nn (3242245123/5000000000) (6484583253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40771303/10000000000) (40771303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2505694931/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-615419551/2500000000) := imul_px (-2505694931/10000000000) (-615419551/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (2093305617/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1069050083/5000000000) := imul_nn (2093305617/10000000000) (1069050083/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3812427099/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1588293489/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (96162373/31250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31069118327/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp196 rp197 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2682503/1048576) := imul_nn (2670969/1048576) (2682503/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1307/512) (5767/1048576) (by norm_num) hx10
  have hc10 : (-1669260047/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285080929/10000000000) := cos_encl2 _ (1307/512) (isub (-1669260047/2000000000) (-8285080929/10000000000) (imul_py (-8315753467/10000000000) (-8315627697/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1909173/625000000) (1909173/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5508300263/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (559985489/1000000000) := sin_encl2 _ (1307/512) (iadd (5508300263/10000000000) (559985489/1000000000) (imul_nn (222161423/400000000) (2777059789/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-2858457/625000000) (2858457/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1296139313/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1275110477/5000000000) := imul_px (-1296139313/5000000000) (-1275110477/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (211937923/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1739259759/10000000000) := imul_nn (211937923/1250000000) (1739259759/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1258143893/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5391246491/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4058432843/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16404189043/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp198 rp199 h1 h2
  have hx11 : (1390671/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1396657/524288) := imul_nn (1390671/524288) (1396657/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1361/512) (2993/524288) (by norm_num) hx11
  have hc11 : (-8880779211/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8827568847/10000000000) := cos_encl2 _ (1361/512) (isub (-8880779211/10000000000) (-8827568847/10000000000) (imul_py (-1106780771/1250000000) (-885410189/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-26533043/10000000000) (26533043/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (919441639/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (939675261/2000000000) := sin_encl2 _ (1361/512) (iadd (919441639/2000000000) (939675261/2000000000) (imul_nn (2323877191/5000000000) (2323915059/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-50546187/10000000000) (50546187/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2627961671/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2587859753/10000000000) := imul_px (-2627961671/10000000000) (-2587859753/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1347701759/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1390323141/10000000000) := imul_nn (1347701759/10000000000) (1390323141/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2404613901/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1401693369/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33815164503/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34198701227/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp200 rp201 h1 h2
  have hx12 : (2882459/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2894949/1048576) := imul_nn (2882459/1048576) (2894949/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2821/1024) (6245/1048576) (by norm_num) hx12
  have hc12 : (-371360433/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4619461777/5000000000) := cos_encl2 _ (2821/1024) (isub (-371360433/400000000) (-4619461777/5000000000) (imul_py (-4630774659/5000000000) (-9261385061/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22461507/10000000000) (22461507/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3716206789/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30612733/80000000) := sin_encl2 _ (2821/1024) (iadd (3716206789/10000000000) (30612733/80000000) (imul_nn (3771365763/10000000000) (3771432651/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27579487/5000000000) (27579487/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-262853707/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-323812681/1250000000) := imul_px (-262853707/1000000000) (-323812681/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (1041987089/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1733447/16000000) := imul_nn (1041987089/10000000000) (1733447/16000000) hp12 hs12 (by norm_num)
  have hS12 : (-223923169/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (21288529/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4357143949/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17641052801/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp202 rp203 h1 h2
  have hx13 : (743709/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (746979/262144) := imul_nn (743709/262144) (746979/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5823/2048) (1635/262144) (by norm_num) hx13
  have hc13 : (-1197077027/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9539765887/10000000000) := cos_encl2 _ (5823/2048) (isub (-1197077027/1250000000) (-9539765887/10000000000) (imul_py (-1194785501/1250000000) (-1911619619/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1145763/625000000) (1145763/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1439790147/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (119954723/400000000) := sin_encl2 _ (5823/2048) (iadd (1439790147/5000000000) (119954723/400000000) (imul_nn (2939195599/10000000000) (293925277/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11923061/2000000000) (11923061/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2603382473/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-128375381/500000000) := imul_px (-2603382473/10000000000) (-128375381/500000000) hp13 hc13 (by norm_num)
  have hi13 : (775002703/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (407617911/5000000000) := imul_nn (775002703/10000000000) (407617911/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1413652821/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-235462233/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7126430859/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2256083839/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp204 rp205 h1 h2
  have hx14 : (382659/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (384317/131072) := imul_nn (382659/131072) (384317/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (749/256) (829/131072) (by norm_num) hx14
  have hc14 : (-4890786741/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9754290379/10000000000) := cos_encl2 _ (749/256) (isub (-4890786741/5000000000) (-9754290379/10000000000) (imul_py (-4884014809/5000000000) (-9767834243/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1692983/1250000000) (1692983/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (259947181/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (550795331/2500000000) := sin_encl2 _ (749/256) (iadd (259947181/1250000000) (550795331/2500000000) (imul_nn (214135797/1000000000) (1070700401/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-30890261/5000000000) (30890261/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2560889313/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2527552531/10000000000) := imul_px (-2560889313/10000000000) (-2527552531/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (16839517/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (288404699/5000000000) := imul_nn (16839517/312500000) (288404699/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1077638991/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4882174861/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36171018839/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18337075411/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp206 rp207 h1 h2
  have hx15 : (3140937/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3154615/1048576) := imul_nn (3140937/1048576) (3154615/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1537/512) (6839/1048576) (by norm_num) hx15
  have hc15 : (-9911740303/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1236671717/1250000000) := cos_encl2 _ (1537/512) (isub (-9911740303/10000000000) (-1236671717/1250000000) (imul_py (-2475665583/2500000000) (-9902451707/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-9077971/10000000000) (9077971/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (82952817/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (45514017/312500000) := sin_encl2 _ (1537/512) (iadd (82952817/625000000) (45514017/312500000) (imul_nn (278366401/2000000000) (1391861611/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64586933/10000000000) (64586933/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1252813193/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-309332969/1250000000) := imul_px (-1252813193/5000000000) (-309332969/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (66397679/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (184090573/5000000000) := imul_nn (66397679/2000000000) (184090573/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-7893821341/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7356838613/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (18251503617/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (578786437/156250000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp208 rp209 h1 h2
  have hx16 : (3216167/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3229913/1048576) := imul_nn (3216167/1048576) (3229913/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6295/2048) (6873/1048576) (by norm_num) hx16
  have hc16 : (-9981427139/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-199446469/200000000) := cos_encl2 _ (6295/2048) (isub (-9981427139/10000000000) (-199446469/200000000) (imul_py (-1995396491/2000000000) (-4988384067/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1111171/2500000000) (1111171/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (306345681/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (37174813/500000000) := sin_encl2 _ (6295/2048) (iadd (306345681/5000000000) (37174813/500000000) (imul_nn (678086527/10000000000) (135620219/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13079033/2000000000) (13079033/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-488377559/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2413377601/10000000000) := imul_px (-488377559/2000000000) (-2413377601/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (148275937/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (181891269/10000000000) := imul_nn (148275937/10000000000) (181891269/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-645981821/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-4885108107/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (36651283171/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (37224223237/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (954122677/2000000000) (5087106841/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (40545482007/10000000000) (41353785503/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-488377559/125000000) (-2413377601/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (390368167/625000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (978356341/1250000000) := iadd (390368167/625000000) (978356341/1250000000) (iadd (1416127981/312500000) (5805111543/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11482326869/10000000000) (-5404150843/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-146570379/80000000) (-447403359/250000000) hM hI16 (by norm_num)
  have f3 := icmul (148275937/625000000) (181891269/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3503547187/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5140580697/10000000000) := isub (3503547187/10000000000) (5140580697/10000000000) (isub (6413807491/10000000000) (7512995689/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (390368167/625000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3503547187/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (65/128) (131/256) (711/640) (4104431/16777216) (390368167/625000000) (3503547187/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (177/160) ≤ t) (h4 : t ≤ (711/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (711/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp210 rp211 h1 h2
  have hx2 : (804041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (807735/1048576) := imul_nn (804041/1048576) (807735/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (787/1024) (1847/1048576) (by norm_num) hx2
  have hc2 : (7176905679/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1440280843/2000000000) := cos_encl2 _ (787/1024) (isub (7176905679/10000000000) (1440280843/2000000000) (imul_nn (718914937/1000000000) (1797290131/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12243691/10000000000) (12243691/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (867286879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6963632317/10000000000) := sin_encl2 _ (787/1024) (iadd (867286879/1250000000) (6963632317/10000000000) (imul_nn (3475479141/5000000000) (6950969067/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-50653/40000000) (50653/40000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5020171691/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (252548389/500000000) := imul_nn (5020171691/10000000000) (252548389/500000000) hp2 hc2 (by norm_num)
  have hi2 : (2426632999/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4884197777/10000000000) := imul_nn (2426632999/5000000000) (4884197777/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15020171691/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (752548389/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2426632999/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4884197777/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp212 rp213 h1 h2
  have hx3 : (1274079/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1279777/1048576) := imul_nn (1274079/1048576) (1279777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1247/1024) (2849/1048576) (by norm_num) hx3
  have hc3 : (3431851151/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (348285321/1000000000) := cos_encl2 _ (1247/1024) (isub (3431851151/10000000000) (348285321/1000000000) (imul_nn (3457345799/10000000000) (1728679281/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3186831/1250000000) (3186831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4686945231/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (939271251/1000000000) := sin_encl2 _ (1247/1024) (iadd (4686945231/5000000000) (939271251/1000000000) (imul_nn (1172910521/1250000000) (2345829701/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4696853/5000000000) (4696853/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1947657947/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (397020931/2000000000) := imul_nn (1947657947/10000000000) (397020931/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5319907959/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (669189749/1250000000) := imul_nn (5319907959/10000000000) (669189749/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8483914819/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3407214487/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10173173957/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10237715769/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp214 rp215 h1 h2
  have hx4 : (803815/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (807449/524288) := imul_nn (803815/524288) (807449/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3147/2048) (1817/524288) (by norm_num) hx4
  have hc4 : (76761867/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376322099/10000000000) := cos_encl2 _ (3147/2048) (isub (76761867/2500000000) (376322099/10000000000) (imul_nn (341683757/10000000000) (34168581/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34636289/10000000000) (34636289/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9992916651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9995345001/10000000000) := sin_encl2 _ (3147/2048) (iadd (9992916651/10000000000) (9995345001/10000000000) (imul_nn (624631301/625000000) (2498540209/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-236833/2000000000) (236833/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (18779249/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (185129001/10000000000) := imul_nn (18779249/1250000000) (185129001/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (122234827/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1229284857/2500000000) := imul_nn (122234827/250000000) (1229284857/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1711806363/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4305300359/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15062567037/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15154855197/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp216 rp217 h1 h2
  have hx5 : (1866857/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1874839/1048576) := imul_nn (1866857/1048576) (1874839/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1827/1024) (3991/1048576) (by norm_num) hx5
  have hc5 : (-430975047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2080464061/10000000000) := cos_encl2 _ (1827/1024) (isub (-430975047/2000000000) (-2080464061/10000000000) (imul_py (-1058838659/5000000000) (-1058830989/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37197917/10000000000) (37197917/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (244126733/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1956252071/2000000000) := sin_encl2 _ (1827/1024) (iadd (244126733/250000000) (1956252071/2000000000) (imul_nn (4886564721/5000000000) (9773200233/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4030061/5000000000) (4030061/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-472842217/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-453652883/5000000000) := imul_px (-472842217/5000000000) (-453652883/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4258618963/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (536573157/1250000000) := imul_nn (4258618963/10000000000) (536573157/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (4043094799/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1631389567/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9660593/5000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19447440453/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp218 rp219 h1 h2
  have hx6 : (2078407/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2087225/1048576) := imul_nn (2078407/1048576) (2087225/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1017/512) (4409/1048576) (by norm_num) hx6
  have hc6 : (-4075234639/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3998260287/10000000000) := cos_encl2 _ (1017/512) (isub (-4075234639/10000000000) (-3998260287/10000000000) (imul_py (-2018382653/5000000000) (-201836481/500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38469333/10000000000) (38469333/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9131963287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1833198269/2000000000) := sin_encl2 _ (1017/512) (iadd (9131963287/10000000000) (1833198269/2000000000) (imul_nn (9148936877/10000000000) (1829803551/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1697359/1000000000) (1697359/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-32582783/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-396804589/2500000000) := imul_px (-32582783/200000000) (-396804589/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1812590817/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3664249221/10000000000) := imul_nn (1812590817/5000000000) (3664249221/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7271620023/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7363338657/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11473183817/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11555844837/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp220 rp221 h1 h2
  have hx7 : (1128615/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1133401/524288) := imul_nn (1128615/524288) (1133401/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2209/1024) (2393/524288) (by norm_num) hx7
  have hc7 : (-1392982283/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5495837663/10000000000) := cos_encl2 _ (2209/1024) (isub (-1392982283/2500000000) (-5495837663/10000000000) (imul_py (-276695611/500000000) (-221354183/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2376057/625000000) (2376057/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1660773893/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8354472937/10000000000) := sin_encl2 _ (2209/1024) (iadd (1660773893/2000000000) (8354472937/10000000000) (imul_nn (416456391/500000000) (4164607291/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5051671/2000000000) (5051671/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-257313901/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2015023247/10000000000) := imul_px (-257313901/1250000000) (-2015023247/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3044575011/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1543251517/5000000000) := imul_nn (3044575011/10000000000) (1543251517/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6242364419/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12711654067/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5198188529/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6549548177/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp222 rp223 h1 h2
  have hx8 : (2411957/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2422347/1048576) := imul_nn (2411957/1048576) (2422347/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4721/2048) (5195/1048576) (by norm_num) hx8
  have hc8 : (-6738040281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6664411211/10000000000) := cos_encl2 _ (4721/2048) (isub (-6738040281/10000000000) (-6664411211/10000000000) (imul_py (-1675316717/2500000000) (-418824039/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36773413/10000000000) (36773413/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (230911749/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7455667747/10000000000) := sin_encl2 _ (4721/2048) (iadd (230911749/312500000) (7455667747/10000000000) (imul_nn (742237631/1000000000) (1484493481/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16600171/5000000000) (16600171/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2324907633/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-570224461/2500000000) := imul_px (-2324907633/10000000000) (-570224461/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (63223723/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (80391229/312500000) := imul_nn (63223723/250000000) (80391229/312500000) hp8 hs8 (by norm_num)
  have hS8 : (2031964241/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10430756223/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5703978313/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7192678009/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp224 rp225 h1 h2
  have hx9 : (159297/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159999/65536) := imul_nn (159297/65536) (159999/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4989/2048) (351/65536) (by norm_num) hx9
  have hc9 : (-7647231921/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7577662021/10000000000) := cos_encl2 _ (4989/2048) (isub (-7647231921/10000000000) (-7577662021/10000000000) (imul_py (-7612501563/10000000000) (-7612392379/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17365179/5000000000) (17365179/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6443718943/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631338639/2500000000) := sin_encl2 _ (4989/2048) (iadd (6443718943/10000000000) (1631338639/2500000000) (imul_nn (3242245123/5000000000) (6484583253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40771303/10000000000) (40771303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-310535119/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1220320077/5000000000) := imul_px (-310535119/1250000000) (-1220320077/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2075415761/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2119827697/10000000000) := imul_nn (2075415761/10000000000) (2119827697/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7675540253/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7990116069/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15297653663/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30890539733/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp226 rp227 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2682503/1048576) := imul_nn (2670969/1048576) (2682503/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1307/512) (5767/1048576) (by norm_num) hx10
  have hc10 : (-1669260047/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285080929/10000000000) := cos_encl2 _ (1307/512) (isub (-1669260047/2000000000) (-8285080929/10000000000) (imul_py (-8315753467/10000000000) (-8315627697/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1909173/625000000) (1909173/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5508300263/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (559985489/1000000000) := sin_encl2 _ (1307/512) (iadd (5508300263/10000000000) (559985489/1000000000) (imul_nn (222161423/400000000) (2777059789/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-2858457/625000000) (2858457/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-513813457/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2527385793/10000000000) := imul_px (-513813457/2000000000) (-2527385793/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (840160763/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (13789491/80000000) := imul_nn (840160763/5000000000) (13789491/80000000) hp10 hs10 (by norm_num)
  have hS10 : (638309121/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1365682569/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8068907213/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8153556527/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp228 rp229 h1 h2
  have hx11 : (1390671/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1396657/524288) := imul_nn (1390671/524288) (1396657/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1361/512) (2993/524288) (by norm_num) hx11
  have hc11 : (-8880779211/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8827568847/10000000000) := cos_encl2 _ (1361/512) (isub (-8880779211/10000000000) (-8827568847/10000000000) (imul_py (-1106780771/1250000000) (-885410189/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-26533043/10000000000) (26533043/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (919441639/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (939675261/2000000000) := sin_encl2 _ (1361/512) (iadd (919441639/2000000000) (939675261/2000000000) (imul_nn (2323877191/5000000000) (2323915059/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-50546187/10000000000) (50546187/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-325432671/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-80116657/312500000) := imul_px (-325432671/1250000000) (-80116657/312500000) hp11 hc11 (by norm_num)
  have hi11 : (1335137077/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (172170157/1250000000) := imul_nn (1335137077/10000000000) (172170157/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (6257529/25000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (724749313/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33610765929/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8497896841/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp230 rp231 h1 h2
  have hx12 : (2882459/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2894949/1048576) := imul_nn (2882459/1048576) (2894949/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2821/1024) (6245/1048576) (by norm_num) hx12
  have hc12 : (-371360433/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4619461777/5000000000) := cos_encl2 _ (2821/1024) (isub (-371360433/400000000) (-4619461777/5000000000) (imul_py (-4630774659/5000000000) (-9261385061/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22461507/10000000000) (22461507/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3716206789/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30612733/80000000) := sin_encl2 _ (2821/1024) (iadd (3716206789/10000000000) (30612733/80000000) (imul_nn (3771365763/10000000000) (3771432651/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27579487/5000000000) (27579487/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1301573117/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-160342367/625000000) := imul_px (-1301573117/5000000000) (-160342367/625000000) hp12 hc12 (by norm_num)
  have hi12 : (1031921763/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1072939031/10000000000) := imul_nn (1031921763/10000000000) (1072939031/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-50067317/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (16675969/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8660671923/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7012905279/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp232 rp233 h1 h2
  have hx13 : (743709/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (746979/262144) := imul_nn (743709/262144) (746979/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5823/2048) (1635/262144) (by norm_num) hx13
  have hc13 : (-1197077027/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9539765887/10000000000) := cos_encl2 _ (5823/2048) (isub (-1197077027/1250000000) (-9539765887/10000000000) (imul_py (-1194785501/1250000000) (-1911619619/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1145763/625000000) (1145763/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1439790147/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (119954723/400000000) := sin_encl2 _ (5823/2048) (iadd (1439790147/5000000000) (119954723/400000000) (imul_nn (2939195599/10000000000) (293925277/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11923061/2000000000) (11923061/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-644357069/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-508382289/2000000000) := imul_px (-644357069/2500000000) (-508382289/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (191819123/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (403554199/5000000000) := imul_nn (191819123/2500000000) (403554199/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-267756291/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-441678413/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4426245523/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35871634793/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp234 rp235 h1 h2
  have hx14 : (382659/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (384317/131072) := imul_nn (382659/131072) (384317/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (749/256) (829/131072) (by norm_num) hx14
  have hc14 : (-4890786741/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9754290379/10000000000) := cos_encl2 _ (749/256) (isub (-4890786741/5000000000) (-9754290379/10000000000) (imul_py (-4884014809/5000000000) (-9767834243/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1692983/1250000000) (1692983/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (259947181/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (550795331/2500000000) := sin_encl2 _ (749/256) (iadd (259947181/1250000000) (550795331/2500000000) (imul_nn (214135797/1000000000) (1070700401/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-30890261/5000000000) (30890261/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2534625103/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2501630767/10000000000) := imul_px (-2534625103/10000000000) (-2501630767/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (533338123/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (285446851/5000000000) := imul_nn (533338123/10000000000) (285446851/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5212188013/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-294376427/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35943302307/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7288505699/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp236 rp237 h1 h2
  have hx15 : (3140937/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3154615/1048576) := imul_nn (3140937/1048576) (3154615/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1537/512) (6839/1048576) (by norm_num) hx15
  have hc15 : (-9911740303/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1236671717/1250000000) := cos_encl2 _ (1537/512) (isub (-9911740303/10000000000) (-1236671717/1250000000) (imul_py (-2475665583/2500000000) (-9902451707/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-9077971/10000000000) (9077971/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (82952817/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (45514017/312500000) := sin_encl2 _ (1537/512) (iadd (82952817/625000000) (45514017/312500000) (imul_nn (278366401/2000000000) (1391861611/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64586933/10000000000) (64586933/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2479260799/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-97944967/400000000) := imul_px (-2479260799/10000000000) (-97944967/400000000) hp15 hc15 (by norm_num)
  have hi15 : (328495057/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (364306941/10000000000) := imul_nn (328495057/10000000000) (364306941/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1922862203/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7158647007/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9067949341/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (9201708859/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (866867411/2500000000) (3755590241/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (40125675833/10000000000) (40890093743/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-7437782397/2000000000) (-293834901/80000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1601058373/2500000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (7916321359/10000000000) := iadd (1601058373/2500000000) (7916321359/10000000000) (iadd (43593145477/10000000000) (2790355249/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1708943783/2000000000) (-7919253251/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-280813869/156250000) (-2196143981/1250000000) hM hI15 (by norm_num)
  have f3 := icmul (985485171/2000000000) (1092920823/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1779914409/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (512540851/1000000000) := isub (1779914409/5000000000) (512540851/1000000000) (isub (9024432933/10000000000) (2010566873/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1601058373/2500000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1779914409/5000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (131/256) (33/64) (711/640) (1049137/4194304) (1601058373/2500000000) (1779914409/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (711/640) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (711/640) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp180 rp181 h1 h2
  have hx2 : (100883/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100883/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (395/512) (237/131072) (by norm_num) hx2
  have hc2 : (7156147273/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3590686037/5000000000) := cos_encl2 _ (395/512) (isub (7156147273/10000000000) (3590686037/5000000000) (imul_nn (7168753813/10000000000) (3584382767/5000000000) pt126.1 hd2.1 (by norm_num)) (imul_px (-630327/500000000) (630327/500000000) pt126.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6959027479/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3492481761/5000000000) := sin_encl2 _ (395/512) (iadd (6959027479/10000000000) (3492481761/5000000000) (imul_nn (6971989801/10000000000) (17430003/25000000) pt126.2 hd2.1 (by norm_num)) (imul_px (-6481161/5000000000) (6481161/5000000000) pt126.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5019223037/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2525286897/5000000000) := imul_nn (5019223037/10000000000) (2525286897/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4880965931/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4912441989/10000000000) := imul_nn (4880965931/10000000000) (4912441989/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15019223037/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7525286897/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4880965931/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4912441989/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp182 rp183 h1 h2
  have hx3 : (39993/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (40167/32768) := imul_nn (39993/32768) (40167/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2505/2048) (87/32768) (by norm_num) hx3
  have hc3 : (338193631/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3431872181/10000000000) := cos_encl2 _ (2505/2048) (isub (338193631/1000000000) (3431872181/10000000000) (imul_nn (3406898241/10000000000) (13627641/40000000) pt127.1 hd3.1 (by norm_num)) (imul_px (-24961931/10000000000) (24961931/10000000000) pt127.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4696337289/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9410798611/10000000000) := sin_encl2 _ (2505/2048) (iadd (4696337289/5000000000) (9410798611/10000000000) (imul_nn (376068801/400000000) (2350438291/2500000000) pt127.2 hd3.1 (by norm_num)) (imul_px (-9045447/10000000000) (9045447/10000000000) pt127.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1927584539/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (392891919/2000000000) := imul_nn (1927584539/10000000000) (392891919/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1338373393/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2693447287/5000000000) := imul_nn (1338373393/2500000000) (2693447287/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2118350947/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17015033389/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10234459503/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10299336563/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp184 rp185 h1 h2
  have hx4 : (1614897/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1621967/1048576) := imul_nn (1614897/1048576) (1621967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3161/2048) (3535/1048576) (by norm_num) hx4
  have hc4 : (59914389/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (307058689/10000000000) := cos_encl2 _ (3161/2048) (isub (59914389/2500000000) (307058689/10000000000) (imul_nn (54671469/2000000000) (2733589/100000000) pt128.1 hd4.1 (by norm_num)) (imul_px (-33699789/10000000000) (33699789/10000000000) pt128.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4997642341/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997184607/10000000000) := sin_encl2 _ (3161/2048) (iadd (4997642341/5000000000) (9997184607/10000000000) (imul_nn (9996206241/10000000000) (1249532881/1250000000) pt128.2 hd4.1 (by norm_num)) (imul_px (-921559/10000000000) (921559/10000000000) pt128.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (117897771/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (151875583/10000000000) := imul_nn (117897771/10000000000) (151875583/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (196684271/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2472374653/5000000000) := imul_nn (196684271/400000000) (2472374653/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17064705347/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4291727243/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7575783139/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15244085869/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp186 rp187 h1 h2
  have hx5 : (937419/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (941621/524288) := imul_nn (937419/524288) (941621/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1835/1024) (2101/524288) (by norm_num) hx5
  have hc5 : (-6978319/31250000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1077425193/5000000000) := cos_encl2 _ (1835/1024) (isub (-6978319/31250000) (-1077425193/5000000000) (imul_py (-1096982521/5000000000) (-68560857/312500000) pt129.1 hd5.1 (by norm_num)) (imul_px (-19548519/5000000000) (19548519/5000000000) pt129.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2436871873/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9765149757/10000000000) := sin_encl2 _ (1835/1024) (iadd (2436871873/2500000000) (9765149757/10000000000) (imul_nn (1951255891/2000000000) (4878178897/5000000000) pt129.2 hd5.1 (by norm_num)) (imul_nx (-8791963/10000000000) (8791963/10000000000) pt129.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-986177903/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-472836443/5000000000) := imul_px (-986177903/10000000000) (-472836443/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (855552171/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4312542401/10000000000) := imul_nn (855552171/2000000000) (4312542401/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4019631861/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8110618043/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19429327133/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1955662827/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp188 rp189 h1 h2
  have hx6 : (65219/32768) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (65501/32768) := imul_nn (65219/32768) (65501/32768) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4085/2048) (141/32768) (by norm_num) hx6
  have hc6 : (-1037947961/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-814661759/2000000000) := cos_encl2 _ (4085/2048) (isub (-1037947961/2500000000) (-814661759/2000000000) (imul_py (-4112569357/10000000000) (-2056265641/5000000000) pt130.1 hd6.1 (by norm_num)) (imul_px (-39222487/10000000000) (39222487/10000000000) pt130.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (142147093/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1141611367/1250000000) := sin_encl2 _ (4085/2048) (iadd (142147093/156250000) (1141611367/1250000000) (imul_nn (36460441/40000000) (4557597319/5000000000) pt130.2 hd6.1 (by norm_num)) (imul_nx (-8848149/5000000000) (8848149/5000000000) pt130.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-835700741/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1628368049/10000000000) := imul_px (-835700741/5000000000) (-1628368049/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3636831617/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1838330053/5000000000) := imul_nn (3636831617/10000000000) (1838330053/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7203562981/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14592868037/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18452927/8000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2904161047/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp190 rp191 h1 h2
  have hx7 : (2266795/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2276693/1048576) := imul_nn (2266795/1048576) (2276693/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4437/2048) (4949/1048576) (by norm_num) hx7
  have hc7 : (-565001363/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785907887/5000000000) := cos_encl2 _ (4437/2048) (isub (-565001363/1000000000) (-2785907887/5000000000) (imul_py (-112218919/200000000) (-2805441727/5000000000) pt131.1 hd7.1 (by norm_num)) (imul_px (-244173/62500000) (244173/62500000) pt131.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8250942501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1660799809/2000000000) := sin_encl2 _ (4437/2048) (iadd (8250942501/10000000000) (1660799809/2000000000) (imul_nn (331096987/400000000) (8277516871/10000000000) pt131.2 hd7.1 (by norm_num)) (imul_nx (-13241087/5000000000) (13241087/5000000000) pt131.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1051643027/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2058467667/10000000000) := imul_px (-1051643027/5000000000) (-2058467667/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3048251961/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (772816073/2500000000) := imul_nn (3048251961/10000000000) (772816073/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (3075959977/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1253440037/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26114410711/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6581138167/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp192 rp193 h1 h2
  have hx8 : (302777/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (302777/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4741/2048) (647/131072) (by norm_num) hx8
  have hc8 : (-851218169/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6737034547/10000000000) := cos_encl2 _ (4741/2048) (isub (-851218169/1250000000) (-6737034547/10000000000) (imul_py (-6773431211/10000000000) (-423334293/625000000) pt132.1 hd8.1 (by norm_num)) (imul_px (-36314141/10000000000) (36314141/10000000000) pt132.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3661573847/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7390107593/10000000000) := sin_encl2 _ (4741/2048) (iadd (3661573847/5000000000) (7390107593/10000000000) (imul_nn (7356582829/10000000000) (3678336229/5000000000) pt132.2 hd8.1 (by norm_num)) (imul_nx (-6687027/2000000000) (6687027/2000000000) pt132.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1184406151/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-581139651/2500000000) := imul_px (-1184406151/5000000000) (-581139651/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (505358429/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (64267373/250000000) := imul_nn (505358429/2000000000) (64267373/250000000) hp8 hs8 (by norm_num)
  have hS8 : (4967513803/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5104920883/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3580150357/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7223811897/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp194 rp195 h1 h2
  have hx9 : (39993/16384) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (40167/16384) := imul_nn (39993/16384) (40167/16384) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2505/1024) (87/16384) (by norm_num) hx9
  have hc9 : (-3856304867/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7644467031/10000000000) := cos_encl2 _ (2505/1024) (isub (-3856304867/5000000000) (-7644467031/10000000000) (imul_py (-7678592511/10000000000) (-3839242127/5000000000) pt133.1 hd9.1 (by norm_num)) (imul_px (-34017223/10000000000) (34017223/10000000000) pt133.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1591330437/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (322347981/500000000) := sin_encl2 _ (2505/1024) (iadd (1591330437/2500000000) (322347981/500000000) (imul_nn (256243821/400000000) (6406185843/10000000000) pt133.2 hd9.1 (by norm_num)) (imul_nx (-40773777/10000000000) (40773777/10000000000) pt133.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2527116651/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-248338047/1000000000) := imul_px (-2527116651/10000000000) (-248338047/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (516959379/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2112413251/10000000000) := imul_nn (516959379/2500000000) (2112413251/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1481582191/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (482903831/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7677260093/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31007660839/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp196 rp197 h1 h2
  have hx10 : (1341143/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1346857/524288) := imul_nn (1341143/524288) (1346857/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2625/1024) (2857/524288) (by norm_num) hx10
  have hc10 : (-52529459/62500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1043129257/1250000000) := cos_encl2 _ (2625/1024) (isub (-52529459/62500000) (-1043129257/1250000000) (imul_py (-4187467961/5000000000) (-4187405787/5000000000) pt134.1 hd10.1 (by norm_num)) (imul_px (-14888759/5000000000) (14888759/5000000000) pt134.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2709376413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1102021791/2000000000) := sin_encl2 _ (2625/1024) (iadd (2709376413/5000000000) (1102021791/2000000000) (imul_nn (5464390323/10000000000) (2732235729/5000000000) pt134.2 hd10.1 (by norm_num)) (imul_nx (-45637497/10000000000) (45637497/10000000000) pt134.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2610421191/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-513735011/2000000000) := imul_px (-2610421191/10000000000) (-513735011/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1667939893/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (427846389/2500000000) := imul_nn (1667939893/10000000000) (427846389/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1199372441/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5157786241/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6475396053/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6543809279/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp198 rp199 h1 h2
  have hx11 : (2793107/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2805101/1048576) := imul_nn (2793107/1048576) (2805101/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5467/2048) (5997/1048576) (by norm_num) hx11
  have hc11 : (-8931895459/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1109965867/1250000000) := cos_encl2 _ (5467/2048) (isub (-8931895459/10000000000) (-1109965867/1250000000) (imul_py (-1113235503/1250000000) (-8905738371/10000000000) pt135.1 hd11.1 (by norm_num)) (imul_px (-5202287/2000000000) (5202287/2000000000) pt135.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2248546497/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2299518087/5000000000) := sin_encl2 _ (5467/2048) (iadd (2248546497/5000000000) (2299518087/5000000000) (imul_nn (4441433/9765625) (284256361/625000000) pt135.2 hd11.1 (by norm_num)) (imul_nx (-25467199/5000000000) (25467199/5000000000) pt135.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2643087769/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2603150239/10000000000) := imul_px (-2643087769/10000000000) (-2603150239/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1318352331/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (34023171/250000000) := imul_nn (1318352331/10000000000) (34023171/250000000) hp11 hs11 (by norm_num)
  have hS11 : (430880399/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1277318001/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8423833149/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6815994647/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp200 rp201 h1 h2
  have hx12 : (2894673/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2907311/1048576) := imul_nn (2894673/1048576) (2907311/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2833/1024) (6319/1048576) (by norm_num) hx12
  have hc12 : (-1865436183/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4641433911/5000000000) := cos_encl2 _ (2833/1024) (isub (-1865436183/2000000000) (-4641433911/5000000000) (imul_py (-186102177/200000000) (-9304939887/10000000000) pt136.1 hd12.1 (by norm_num)) (imul_px (-4414413/2000000000) (4414413/2000000000) pt136.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (721300161/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3718717473/10000000000) := sin_encl2 _ (2833/1024) (iadd (721300161/2000000000) (3718717473/10000000000) (imul_nn (732515177/2000000000) (3662642393/10000000000) pt136.2 hd12.1 (by norm_num)) (imul_nx (-1401877/250000000) (1401877/250000000) pt136.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2640759609/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2602822979/10000000000) := imul_px (-2640759609/10000000000) (-2602822979/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (126403329/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (131607811/1250000000) := imul_nn (126403329/1250000000) (131607811/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-243178807/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-48186977/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8676639807/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35132835723/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp202 rp203 h1 h2
  have hx13 : (2987829/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3000523/1048576) := imul_nn (2987829/1048576) (3000523/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (731/256) (6347/1048576) (by norm_num) hx13
  have hc13 : (-4805267091/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1197023891/1250000000) := cos_encl2 _ (731/256) (isub (-4805267091/5000000000) (-1197023891/1250000000) (imul_py (-299795329/312500000) (-4796637391/5000000000) pt137.1 hd13.1 (by norm_num)) (imul_px (-8541827/5000000000) (8541827/5000000000) pt137.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (110569513/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (720106821/2500000000) := sin_encl2 _ (731/256) (iadd (110569513/400000000) (720106821/2500000000) (imul_nn (1411153351/5000000000) (2822358407/10000000000) pt137.2 hd13.1 (by norm_num)) (imul_nx (-58068877/10000000000) (58068877/10000000000) pt137.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2612602999/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1288655507/5000000000) := imul_px (-2612602999/10000000000) (-1288655507/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (185989933/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (195759487/2500000000) := imul_nn (185989933/2500000000) (195759487/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-3098960613/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2625497991/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (443131487/125000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35915873671/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp204 rp205 h1 h2
  have hx14 : (192137/65536) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (192951/65536) := imul_nn (192137/65536) (192951/65536) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6017/2048) (407/65536) (by norm_num) hx14
  have hc14 : (-4902999333/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9780695173/10000000000) := cos_encl2 _ (6017/2048) (isub (-4902999333/5000000000) (-9780695173/10000000000) (imul_py (-9793441349/10000000000) (-979325249/1000000000) pt138.1 hd14.1 (by norm_num)) (imul_px (-12557317/10000000000) (12557317/10000000000) pt138.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1961146107/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2082826051/10000000000) := sin_encl2 _ (6017/2048) (iadd (1961146107/10000000000) (2082826051/10000000000) (imul_nn (1010983291/5000000000) (252750697/1250000000) pt138.2 hd14.1 (by norm_num)) (imul_nx (-2432819/400000000) (2432819/400000000) pt138.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2567284009/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2534394597/10000000000) := imul_px (-2567284009/10000000000) (-2534394597/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (254088181/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (109059897/2000000000) := imul_nn (254088181/5000000000) (109059897/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2833122311/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1289973147/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (17979347661/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9115293289/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp206 rp207 h1 h2
  have hx15 : (3154251/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3167925/1048576) := imul_nn (3154251/1048576) (3167925/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3087/1024) (6837/1048576) (by norm_num) hx15
  have hc15 : (-9927788871/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-495553411/500000000) := cos_encl2 _ (3087/1024) (isub (-9927788871/10000000000) (-495553411/500000000) (imul_py (-1239941747/1250000000) (-1983864623/2000000000) pt139.1 hd15.1 (by norm_num)) (imul_px (-1650979/2000000000) (1650979/2000000000) pt139.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (600665233/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (665356743/5000000000) := sin_encl2 _ (3087/1024) (iadd (600665233/5000000000) (665356743/5000000000) (imul_nn (1266008519/10000000000) (1266035433/10000000000) pt139.2 hd15.1 (by norm_num)) (imul_nx (-64678053/10000000000) (64678053/10000000000) pt139.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-501936673/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1239544867/5000000000) := imul_px (-501936673/2000000000) (-1239544867/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (300492939/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (67279221/2000000000) := imul_nn (300492939/10000000000) (67279221/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8175927987/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3819491161/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36259188261/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (36797569261/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp208 rp209 h1 h2
  have hx16 : (3229795/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3243933/1048576) := imul_nn (3229795/1048576) (3243933/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3161/1024) (7069/1048576) (by norm_num) hx16
  have hc16 : (-9988739317/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4990571873/5000000000) := cos_encl2 _ (3161/1024) (isub (-9988739317/10000000000) (-4990571873/5000000000) (imul_py (-9985054983/10000000000) (-124810351/125000000) pt140.1 hd16.1 (by norm_num)) (imul_px (-1842167/5000000000) (1842167/5000000000) pt140.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (239593293/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (613827979/10000000000) := sin_encl2 _ (3161/1024) (iadd (239593293/5000000000) (613827979/10000000000) (imul_nn (34156317/625000000) (546513493/10000000000) pt140.2 hd16.1 (by norm_num)) (imul_nx (-33657243/5000000000) (33657243/5000000000) pt140.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2443676669/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2415512179/10000000000) := imul_px (-2443676669/10000000000) (-2415512179/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (115966773/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (37542203/2500000000) := imul_nn (115966773/10000000000) (37542203/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-663725291/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-10054494501/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18187577517/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (36947738073/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp238 rp239 h1 h2
  have hx17 : (3300417/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3314623/1048576) := imul_nn (3300417/1048576) (3314623/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1615/512) (7103/1048576) (by norm_num) hx17
  have hc17 : (-500002679/500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1999620611/2000000000) := cos_encl2 _ (1615/512) (isub (-500002679/500000000) (-1999620611/2000000000) (imul_py (-399967721/400000000) (-999896361/1000000000) pt141.1 hd17.1 (by norm_num)) (imul_nx (-172111/2000000000) (172111/2000000000) pt141.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-97386409/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2965093/500000000) := sin_encl2 _ (1615/512) (iadd (-97386409/5000000000) (-2965093/500000000) (imul_py (-127038797/10000000000) (-127035881/10000000000) pt141.2 hd17.1 (by norm_num)) (imul_nx (-67734021/10000000000) (67734021/10000000000) pt141.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2372276381/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2345705823/10000000000) := imul_px (-2372276381/10000000000) (-2345705823/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-46205249/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-13913111/10000000000) := imul_px (-46205249/10000000000) (-13913111/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-12991881037/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3100050081/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (7265789957/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (18466912481/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (3027392657/5000000000) (799305181/1250000000) hM hS17 (by norm_num)
  have e2 := imul_nn (40359192651/10000000000) (20602149237/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-40328698477/10000000000) (-39876998991/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (23770623/39062500) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (7721740931/10000000000) := iadd (23770623/39062500) (7721740931/10000000000) (iadd (9282795593/2000000000) (23799369961/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7247033641/5000000000) (-13775847547/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-9089183487/5000000000) (-4434686253/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (-785489233/10000000000) (-236522887/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3481200617/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (259400433/500000000) := isub (3481200617/10000000000) (259400433/500000000) (isub (324467773/1000000000) (4402519427/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (23770623/39062500)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3481200617/10000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (65/128) (131/256) (357/320) (1989999/8388608) (23770623/39062500) (3481200617/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (711/640) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (711/640) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp210 rp211 h1 h2
  have hx2 : (100883/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100883/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (395/512) (237/131072) (by norm_num) hx2
  have hc2 : (7156147273/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3590686037/5000000000) := cos_encl2 _ (395/512) (isub (7156147273/10000000000) (3590686037/5000000000) (imul_nn (7168753813/10000000000) (3584382767/5000000000) pt126.1 hd2.1 (by norm_num)) (imul_px (-630327/500000000) (630327/500000000) pt126.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6959027479/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3492481761/5000000000) := sin_encl2 _ (395/512) (iadd (6959027479/10000000000) (3492481761/5000000000) (imul_nn (6971989801/10000000000) (17430003/25000000) pt126.2 hd2.1 (by norm_num)) (imul_px (-6481161/5000000000) (6481161/5000000000) pt126.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (25028257/50000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2518458753/5000000000) := imul_nn (25028257/50000000) (2518458753/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1216942033/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4899159197/10000000000) := imul_nn (1216942033/2500000000) (4899159197/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (75028257/50000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7518458753/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1216942033/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4899159197/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp212 rp213 h1 h2
  have hx3 : (39993/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (40167/32768) := imul_nn (39993/32768) (40167/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2505/2048) (87/32768) (by norm_num) hx3
  have hc3 : (338193631/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3431872181/10000000000) := cos_encl2 _ (2505/2048) (isub (338193631/1000000000) (3431872181/10000000000) (imul_nn (3406898241/10000000000) (13627641/40000000) pt127.1 hd3.1 (by norm_num)) (imul_px (-24961931/10000000000) (24961931/10000000000) pt127.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4696337289/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9410798611/10000000000) := sin_encl2 _ (2505/2048) (iadd (4696337289/5000000000) (9410798611/10000000000) (imul_nn (376068801/400000000) (2350438291/2500000000) pt127.2 hd3.1 (by norm_num)) (imul_px (-9045447/10000000000) (9045447/10000000000) pt127.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (479832519/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (7824189/40000000) := imul_nn (479832519/2500000000) (7824189/40000000) hp3 hc3 (by norm_num)
  have hi3 : (1332642099/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2681913219/5000000000) := imul_nn (1332642099/2500000000) (2681913219/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4231245369/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4248241189/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (637396033/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2052597127/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp214 rp215 h1 h2
  have hx4 : (1614897/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1621967/1048576) := imul_nn (1614897/1048576) (1621967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3161/2048) (3535/1048576) (by norm_num) hx4
  have hc4 : (59914389/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (307058689/10000000000) := cos_encl2 _ (3161/2048) (isub (59914389/2500000000) (307058689/10000000000) (imul_nn (54671469/2000000000) (2733589/100000000) pt128.1 hd4.1 (by norm_num)) (imul_px (-33699789/10000000000) (33699789/10000000000) pt128.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4997642341/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997184607/10000000000) := sin_encl2 _ (3161/2048) (iadd (4997642341/5000000000) (9997184607/10000000000) (imul_nn (9996206241/10000000000) (1249532881/1250000000) pt128.2 hd4.1 (by norm_num)) (imul_px (-921559/10000000000) (921559/10000000000) pt128.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (117261059/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (30211071/2000000000) := imul_nn (117261059/10000000000) (30211071/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1222637931/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4918044409/10000000000) := imul_nn (1222637931/2500000000) (4918044409/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3408448507/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17144020111/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3772222063/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3795257511/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp216 rp217 h1 h2
  have hx5 : (937419/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (941621/524288) := imul_nn (937419/524288) (941621/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1835/1024) (2101/524288) (by norm_num) hx5
  have hc5 : (-6978319/31250000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1077425193/5000000000) := cos_encl2 _ (1835/1024) (isub (-6978319/31250000) (-1077425193/5000000000) (imul_py (-1096982521/5000000000) (-68560857/312500000) pt129.1 hd5.1 (by norm_num)) (imul_px (-19548519/5000000000) (19548519/5000000000) pt129.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2436871873/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9765149757/10000000000) := sin_encl2 _ (1835/1024) (iadd (2436871873/2500000000) (9765149757/10000000000) (imul_nn (1951255891/2000000000) (4878178897/5000000000) pt129.2 hd5.1 (by norm_num)) (imul_nx (-8791963/10000000000) (8791963/10000000000) pt129.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-244999341/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-58734137/625000000) := imul_px (-244999341/2500000000) (-58734137/625000000) hp5 hc5 (by norm_num)
  have hi5 : (2125475699/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4285514989/10000000000) := imul_nn (2125475699/5000000000) (4285514989/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16062245171/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16204273919/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (386796793/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19466545033/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp218 rp219 h1 h2
  have hx6 : (65219/32768) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (65501/32768) := imul_nn (65219/32768) (65501/32768) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4085/2048) (141/32768) (by norm_num) hx6
  have hc6 : (-1037947961/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-814661759/2000000000) := cos_encl2 _ (4085/2048) (isub (-1037947961/2500000000) (-814661759/2000000000) (imul_py (-4112569357/10000000000) (-2056265641/5000000000) pt130.1 hd6.1 (by norm_num)) (imul_px (-39222487/10000000000) (39222487/10000000000) pt130.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (142147093/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1141611367/1250000000) := sin_encl2 _ (4085/2048) (iadd (142147093/156250000) (1141611367/1250000000) (imul_nn (36460441/40000000) (4557597319/5000000000) pt130.2 hd6.1 (by norm_num)) (imul_nx (-8848149/5000000000) (8848149/5000000000) pt130.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1659744097/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-808505453/5000000000) := imul_px (-1659744097/10000000000) (-808505453/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1805733167/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (912754203/2500000000) := imul_nn (1805733167/5000000000) (912754203/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (7201250537/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14587263013/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (89653539/39062500) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4623512369/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp220 rp221 h1 h2
  have hx7 : (2266795/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2276693/1048576) := imul_nn (2266795/1048576) (2276693/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4437/2048) (4949/1048576) (by norm_num) hx7
  have hc7 : (-565001363/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785907887/5000000000) := cos_encl2 _ (4437/2048) (isub (-565001363/1000000000) (-2785907887/5000000000) (imul_py (-112218919/200000000) (-2805441727/5000000000) pt131.1 hd7.1 (by norm_num)) (imul_px (-244173/62500000) (244173/62500000) pt131.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8250942501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1660799809/2000000000) := sin_encl2 _ (4437/2048) (iadd (8250942501/10000000000) (1660799809/2000000000) (imul_nn (331096987/400000000) (8277516871/10000000000) pt131.2 hd7.1 (by norm_num)) (imul_nx (-13241087/5000000000) (13241087/5000000000) pt131.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2087358993/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2042880267/10000000000) := imul_px (-2087358993/10000000000) (-2042880267/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1512584793/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3067855799/10000000000) := imul_nn (1512584793/5000000000) (3067855799/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12315142081/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6272191373/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2597647557/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6546354411/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp222 rp223 h1 h2
  have hx8 : (302777/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (302777/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4741/2048) (647/131072) (by norm_num) hx8
  have hc8 : (-851218169/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6737034547/10000000000) := cos_encl2 _ (4741/2048) (isub (-851218169/1250000000) (-6737034547/10000000000) (imul_py (-6773431211/10000000000) (-423334293/625000000) pt132.1 hd8.1 (by norm_num)) (imul_px (-36314141/10000000000) (36314141/10000000000) pt132.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3661573847/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7390107593/10000000000) := sin_encl2 _ (4741/2048) (iadd (3661573847/5000000000) (7390107593/10000000000) (imul_nn (7356582829/10000000000) (3678336229/5000000000) pt132.2 hd8.1 (by norm_num)) (imul_nx (-6687027/2000000000) (6687027/2000000000) pt132.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1174824451/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-461150643/2000000000) := imul_px (-1174824451/5000000000) (-461150643/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2506350713/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1274949157/5000000000) := imul_nn (2506350713/10000000000) (1274949157/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (9965493179/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10238629531/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28482826283/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14367657979/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp224 rp225 h1 h2
  have hx9 : (39993/16384) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (40167/16384) := imul_nn (39993/16384) (40167/16384) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2505/1024) (87/16384) (by norm_num) hx9
  have hc9 : (-3856304867/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7644467031/10000000000) := cos_encl2 _ (2505/1024) (isub (-3856304867/5000000000) (-7644467031/10000000000) (imul_py (-7678592511/10000000000) (-3839242127/5000000000) pt133.1 hd9.1 (by norm_num)) (imul_px (-34017223/10000000000) (34017223/10000000000) pt133.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1591330437/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (322347981/500000000) := sin_encl2 _ (2505/1024) (iadd (1591330437/2500000000) (322347981/500000000) (imul_nn (256243821/400000000) (6406185843/10000000000) pt133.2 hd9.1 (by norm_num)) (imul_nx (-40773777/10000000000) (40773777/10000000000) pt133.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2505519599/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2462156947/10000000000) := imul_px (-2505519599/10000000000) (-2462156947/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (512541329/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1047180153/5000000000) := imul_nn (512541329/2500000000) (1047180153/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (372998679/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (972059073/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30532991599/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3853709533/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp226 rp227 h1 h2
  have hx10 : (1341143/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1346857/524288) := imul_nn (1341143/524288) (1346857/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2625/1024) (2857/524288) (by norm_num) hx10
  have hc10 : (-52529459/62500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1043129257/1250000000) := cos_encl2 _ (2625/1024) (isub (-52529459/62500000) (-1043129257/1250000000) (imul_py (-4187467961/5000000000) (-4187405787/5000000000) pt134.1 hd10.1 (by norm_num)) (imul_px (-14888759/5000000000) (14888759/5000000000) pt134.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2709376413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1102021791/2000000000) := sin_encl2 _ (2625/1024) (iadd (2709376413/5000000000) (1102021791/2000000000) (imul_nn (5464390323/10000000000) (2732235729/5000000000) pt134.2 hd10.1 (by norm_num)) (imul_nx (-45637497/10000000000) (45637497/10000000000) pt134.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1293523701/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2545674653/10000000000) := imul_px (-1293523701/5000000000) (-2545674653/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (413251211/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (848030879/5000000000) := imul_nn (413251211/2500000000) (848030879/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2436463089/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5230797931/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32185996443/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16262869011/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp228 rp229 h1 h2
  have hx11 : (2793107/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2805101/1048576) := imul_nn (2793107/1048576) (2805101/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5467/2048) (5997/1048576) (by norm_num) hx11
  have hc11 : (-8931895459/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1109965867/1250000000) := cos_encl2 _ (5467/2048) (isub (-8931895459/10000000000) (-1109965867/1250000000) (imul_py (-1113235503/1250000000) (-8905738371/10000000000) pt135.1 hd11.1 (by norm_num)) (imul_px (-5202287/2000000000) (5202287/2000000000) pt135.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2248546497/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2299518087/5000000000) := sin_encl2 _ (5467/2048) (iadd (2248546497/5000000000) (2299518087/5000000000) (imul_nn (4441433/9765625) (284256361/625000000) pt135.2 hd11.1 (by norm_num)) (imul_nx (-25467199/5000000000) (25467199/5000000000) pt135.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2618446447/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2578880957/10000000000) := imul_px (-2618446447/10000000000) (-2578880957/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (52242451/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (269647803/2000000000) := imul_nn (52242451/400000000) (269647803/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2254479731/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1325958487/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16746028859/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33873977037/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp230 rp231 h1 h2
  have hx12 : (2894673/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2907311/1048576) := imul_nn (2894673/1048576) (2907311/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2833/1024) (6319/1048576) (by norm_num) hx12
  have hc12 : (-1865436183/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4641433911/5000000000) := cos_encl2 _ (2833/1024) (isub (-1865436183/2000000000) (-4641433911/5000000000) (imul_py (-186102177/200000000) (-9304939887/10000000000) pt136.1 hd12.1 (by norm_num)) (imul_px (-4414413/2000000000) (4414413/2000000000) pt136.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (721300161/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3718717473/10000000000) := sin_encl2 _ (2833/1024) (iadd (721300161/2000000000) (3718717473/10000000000) (imul_nn (732515177/2000000000) (3662642393/10000000000) pt136.2 hd12.1 (by norm_num)) (imul_nx (-1401877/250000000) (1401877/250000000) pt136.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2615250707/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2577680381/10000000000) := imul_px (-2615250707/10000000000) (-2577680381/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (250364611/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1042692169/10000000000) := imul_nn (250364611/2500000000) (1042692169/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-11274093/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (74236593/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17246758081/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17458334603/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp232 rp233 h1 h2
  have hx13 : (2987829/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3000523/1048576) := imul_nn (2987829/1048576) (3000523/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (731/256) (6347/1048576) (by norm_num) hx13
  have hc13 : (-4805267091/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1197023891/1250000000) := cos_encl2 _ (731/256) (isub (-4805267091/5000000000) (-1197023891/1250000000) (imul_py (-299795329/312500000) (-4796637391/5000000000) pt137.1 hd13.1 (by norm_num)) (imul_px (-8541827/5000000000) (8541827/5000000000) pt137.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (110569513/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (720106821/2500000000) := sin_encl2 _ (731/256) (iadd (110569513/400000000) (720106821/2500000000) (imul_nn (1411153351/5000000000) (2822358407/10000000000) pt137.2 hd13.1 (by norm_num)) (imul_nx (-58068877/10000000000) (58068877/10000000000) pt137.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2586556879/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1275808553/5000000000) := imul_px (-2586556879/10000000000) (-1275808553/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (736542997/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (775231519/10000000000) := imul_nn (736542997/10000000000) (775231519/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-589465571/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2477380513/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35230059159/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1427676029/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp234 rp235 h1 h2
  have hx14 : (192137/65536) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (192951/65536) := imul_nn (192137/65536) (192951/65536) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6017/2048) (407/65536) (by norm_num) hx14
  have hc14 : (-4902999333/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9780695173/10000000000) := cos_encl2 _ (6017/2048) (isub (-4902999333/5000000000) (-9780695173/10000000000) (imul_py (-9793441349/10000000000) (-979325249/1000000000) pt138.1 hd14.1 (by norm_num)) (imul_px (-12557317/10000000000) (12557317/10000000000) pt138.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1961146107/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2082826051/10000000000) := sin_encl2 _ (6017/2048) (iadd (1961146107/10000000000) (2082826051/10000000000) (imul_nn (1010983291/5000000000) (252750697/1250000000) pt138.2 hd14.1 (by norm_num)) (imul_nx (-2432819/400000000) (2432819/400000000) pt138.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-317619277/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2508402663/10000000000) := imul_px (-317619277/1250000000) (-2508402663/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (502964669/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (539706951/10000000000) := imul_nn (502964669/10000000000) (539706951/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5488282071/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-623222897/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8933255957/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9057901919/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp236 rp237 h1 h2
  have hx15 : (3154251/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3167925/1048576) := imul_nn (3154251/1048576) (3167925/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3087/1024) (6837/1048576) (by norm_num) hx15
  have hc15 : (-9927788871/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-495553411/500000000) := cos_encl2 _ (3087/1024) (isub (-9927788871/10000000000) (-495553411/500000000) (imul_py (-1239941747/1250000000) (-1983864623/2000000000) pt139.1 hd15.1 (by norm_num)) (imul_px (-1650979/2000000000) (1650979/2000000000) pt139.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (600665233/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (665356743/5000000000) := sin_encl2 _ (3087/1024) (iadd (600665233/5000000000) (665356743/5000000000) (imul_nn (1266008519/10000000000) (1266035433/10000000000) pt139.2 hd15.1 (by norm_num)) (imul_nx (-64678053/10000000000) (64678053/10000000000) pt139.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-155204693/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-490600717/2000000000) := imul_px (-155204693/625000000) (-490600717/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (297331011/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (332856359/10000000000) := imul_nn (297331011/10000000000) (332856359/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-7971557159/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7438786761/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36030354839/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7312892807/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp240 rp241 h1 h2
  have hx16 : (3229795/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3243933/1048576) := imul_nn (3229795/1048576) (3243933/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3161/1024) (7069/1048576) (by norm_num) hx16
  have hc16 : (-9988739317/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4990571873/5000000000) := cos_encl2 _ (3161/1024) (isub (-9988739317/10000000000) (-4990571873/5000000000) (imul_py (-9985054983/10000000000) (-124810351/125000000) pt140.1 hd16.1 (by norm_num)) (imul_px (-1842167/5000000000) (1842167/5000000000) pt140.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (239593293/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (613827979/10000000000) := sin_encl2 _ (3161/1024) (iadd (239593293/5000000000) (613827979/10000000000) (imul_nn (34156317/625000000) (546513493/10000000000) pt140.2 hd16.1 (by norm_num)) (imul_nx (-33657243/5000000000) (33657243/5000000000) pt140.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2417353343/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-298686581/1250000000) := imul_px (-2417353343/10000000000) (-298686581/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (28679399/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (148551191/10000000000) := imul_nn (28679399/2500000000) (148551191/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5194455251/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-9828279409/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7229014487/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (18356507613/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (2380286419/5000000000) (5072710207/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (5019364551/1250000000) (10239489403/2500000000) hT hI16 (by norm_num)
  have e3 := icmul (-2417353343/625000000) (-298686581/78125000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (3118917879/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (7798785451/10000000000) := iadd (3118917879/5000000000) (7798785451/10000000000) (iadd (22457744623/5000000000) (46030667819/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11590128279/10000000000) (-2183720831/2000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-8963138483/5000000000) (-875388473/500000000) hM hI16 (by norm_num)
  have f3 := icmul (28679399/156250000) (148551191/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (28326577/80000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (206887651/400000000) := isub (28326577/80000000) (206887651/400000000) (isub (5917641181/10000000000) (7007672811/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3118917879/5000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (28326577/80000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (131/256) (33/64) (357/320) (2030109/8388608) (3118917879/5000000000) (28326577/80000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (177/160) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (711/640) with g2 | g2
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
    rcases le_total t (711/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (177/160) ≤ |s.im| → |s.im| ≤ (357/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c50
end EM

#print axioms EM.RB_T120_c50.zeta_ne_zero_rect
