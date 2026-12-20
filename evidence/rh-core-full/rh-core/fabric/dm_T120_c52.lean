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

namespace RB_T120_c52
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

theorem pt0 : ((7189160523/10000000000) ≤ Real.cos (787/1024) ∧ Real.cos (787/1024) ≤ (1797290131/2500000000)) ∧ ((3475484533/5000000000) ≤ Real.sin (787/1024) ∧ Real.sin (787/1024) ≤ (6950969067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3457358561/10000000000) ≤ Real.cos (1247/1024) ∧ Real.cos (1247/1024) ≤ (1728679281/5000000000)) ∧ ((9383318803/10000000000) ≤ Real.sin (1247/1024) ∧ Real.sin (1247/1024) ≤ (2345829701/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((341685809/10000000000) ≤ Real.cos (3147/2048) ∧ Real.cos (3147/2048) ≤ (34168581/1000000000)) ∧ ((1998832167/2000000000) ≤ Real.sin (3147/2048) ∧ Real.sin (3147/2048) ≤ (2498540209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1058838659/5000000000) ≤ Real.cos (1827/1024) ∧ Real.cos (1827/1024) ≤ (-2117677317/10000000000)) ∧ ((1221650029/1250000000) ≤ Real.sin (1827/1024) ∧ Real.sin (1827/1024) ≤ (9773200233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2018382653/5000000000) ≤ Real.cos (1017/512) ∧ Real.cos (1017/512) ≤ (-807353061/2000000000)) ∧ ((4574508877/5000000000) ≤ Real.sin (1017/512) ∧ Real.sin (1017/512) ≤ (1829803551/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-276695611/500000000) ≤ Real.cos (2209/1024) ∧ Real.cos (2209/1024) ≤ (-5533912219/10000000000)) ∧ ((8329214581/10000000000) ≤ Real.sin (2209/1024) ∧ Real.sin (2209/1024) ≤ (4164607291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1675316717/2500000000) ≤ Real.cos (4721/2048) ∧ Real.cos (4721/2048) ≤ (-6701266867/10000000000)) ∧ ((1855616851/2500000000) ≤ Real.sin (4721/2048) ∧ Real.sin (4721/2048) ≤ (1484493481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7612501563/10000000000) ≤ Real.cos (4989/2048) ∧ Real.cos (4989/2048) ≤ (-3806250781/5000000000)) ∧ ((1621145813/2500000000) ≤ Real.sin (4989/2048) ∧ Real.sin (4989/2048) ≤ (6484583253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8315753467/10000000000) ≤ Real.cos (1307/512) ∧ Real.cos (1307/512) ≤ (-4157876733/5000000000)) ∧ ((5554119577/10000000000) ≤ Real.sin (1307/512) ∧ Real.sin (1307/512) ≤ (2777059789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1106780771/1250000000) ≤ Real.cos (1361/512) ∧ Real.cos (1361/512) ≤ (-8854246167/10000000000)) ∧ ((4647830117/10000000000) ≤ Real.sin (1361/512) ∧ Real.sin (1361/512) ≤ (2323915059/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4630774659/5000000000) ≤ Real.cos (2821/1024) ∧ Real.cos (2821/1024) ≤ (-9261549317/10000000000)) ∧ ((75428653/200000000) ≤ Real.sin (2821/1024) ∧ Real.sin (2821/1024) ≤ (3771432651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1194785501/1250000000) ≤ Real.cos (5823/2048) ∧ Real.cos (5823/2048) ≤ (-9558284007/10000000000)) ∧ ((2939252769/10000000000) ≤ Real.sin (5823/2048) ∧ Real.sin (5823/2048) ≤ (293925277/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((7168765533/10000000000) ≤ Real.cos (395/512) ∧ Real.cos (395/512) ≤ (3584382767/5000000000)) ∧ ((6972001199/10000000000) ≤ Real.sin (395/512) ∧ Real.sin (395/512) ≤ (17430003/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((3406910249/10000000000) ≤ Real.cos (2505/2048) ∧ Real.cos (2505/2048) ≤ (13627641/40000000)) ∧ ((9401753163/10000000000) ≤ Real.sin (2505/2048) ∧ Real.sin (2505/2048) ≤ (2350438291/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((273358899/10000000000) ≤ Real.cos (3161/2048) ∧ Real.cos (3161/2048) ≤ (2733589/100000000)) ∧ ((9996263047/10000000000) ≤ Real.sin (3161/2048) ∧ Real.sin (3161/2048) ≤ (1249532881/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-1096982521/5000000000) ≤ Real.cos (1835/1024) ∧ Real.cos (1835/1024) ≤ (-2193965041/10000000000)) ∧ ((9756357793/10000000000) ≤ Real.sin (1835/1024) ∧ Real.sin (1835/1024) ≤ (4878178897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-4112569357/10000000000) ≤ Real.cos (4085/2048) ∧ Real.cos (4085/2048) ≤ (-1028142339/2500000000)) ∧ ((9115194637/10000000000) ≤ Real.sin (4085/2048) ∧ Real.sin (4085/2048) ≤ (4557597319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-112218919/200000000) ≤ Real.cos (4437/2048) ∧ Real.cos (4437/2048) ≤ (-5610945949/10000000000)) ∧ ((827751687/1000000000) ≤ Real.sin (4437/2048) ∧ Real.sin (4437/2048) ≤ (8277516871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-6773431211/10000000000) ≤ Real.cos (4741/2048) ∧ Real.cos (4741/2048) ≤ (-677343121/1000000000)) ∧ ((7356672457/10000000000) ≤ Real.sin (4741/2048) ∧ Real.sin (4741/2048) ≤ (3678336229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-7678592511/10000000000) ≤ Real.cos (2505/1024) ∧ Real.cos (2505/1024) ≤ (-767859251/1000000000)) ∧ ((3203092921/5000000000) ≤ Real.sin (2505/1024) ∧ Real.sin (2505/1024) ≤ (6406185843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-4187467961/5000000000) ≤ Real.cos (2625/1024) ∧ Real.cos (2625/1024) ≤ (-8374935921/10000000000)) ∧ ((5464471457/10000000000) ≤ Real.sin (2625/1024) ∧ Real.sin (2625/1024) ≤ (2732235729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-1113235503/1250000000) ≤ Real.cos (5467/2048) ∧ Real.cos (5467/2048) ≤ (-8905884023/10000000000)) ∧ ((181924071/400000000) ≤ Real.sin (5467/2048) ∧ Real.sin (5467/2048) ≤ (284256361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-186102177/200000000) ≤ Real.cos (2833/1024) ∧ Real.cos (2833/1024) ≤ (-9305108849/10000000000)) ∧ ((457830299/1250000000) ≤ Real.sin (2833/1024) ∧ Real.sin (2833/1024) ≤ (3662642393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-299795329/312500000) ≤ Real.cos (731/256) ∧ Real.cos (731/256) ≤ (-9593450527/10000000000)) ∧ ((1411179203/5000000000) ≤ Real.sin (731/256) ∧ Real.sin (731/256) ≤ (2822358407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-9793441349/10000000000) ≤ Real.cos (6017/2048) ∧ Real.cos (6017/2048) ≤ (-2448360337/2500000000)) ∧ ((80880223/400000000) ≤ Real.sin (6017/2048) ∧ Real.sin (6017/2048) ≤ (252750697/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-4884014809/5000000000) ≤ Real.cos (749/256) ∧ Real.cos (749/256) ≤ (-9768029617/10000000000)) ∧ ((2141400801/10000000000) ≤ Real.sin (749/256) ∧ Real.sin (749/256) ≤ (1070700401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-2475665583/2500000000) ≤ Real.cos (1537/512) ∧ Real.cos (1537/512) ≤ (-9902662331/10000000000)) ∧ ((139186161/1000000000) ≤ Real.sin (1537/512) ∧ Real.sin (1537/512) ≤ (1391861611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-1239941747/1250000000) ≤ Real.cos (3087/1024) ∧ Real.cos (3087/1024) ≤ (-396781359/400000000)) ∧ ((158254429/1250000000) ≤ Real.sin (3087/1024) ∧ Real.sin (3087/1024) ≤ (1266035433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-9985054983/10000000000) ≤ Real.cos (3161/1024) ∧ Real.cos (3161/1024) ≤ (-4992527491/5000000000)) ∧ ((136628373/2500000000) ≤ Real.sin (3161/1024) ∧ Real.sin (3161/1024) ≤ (546513493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (177/160) ≤ t) (h4 : t ≤ (711/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (711/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (804041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (807735/1048576) := imul_nn (804041/1048576) (807735/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (787/1024) (1847/1048576) (by norm_num) hx2
  have hc2 : (7176905679/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1440280843/2000000000) := cos_encl2 _ (787/1024) (isub (7176905679/10000000000) (1440280843/2000000000) (imul_nn (718914937/1000000000) (1797290131/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12243691/10000000000) (12243691/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (867286879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6963632317/10000000000) := sin_encl2 _ (787/1024) (iadd (867286879/1250000000) (6963632317/10000000000) (imul_nn (3475479141/5000000000) (6950969067/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-50653/40000000) (50653/40000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2503298523/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (629663789/1250000000) := imul_nn (2503298523/5000000000) (629663789/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (484014267/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (974198249/2000000000) := imul_nn (484014267/1000000000) (974198249/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7503298523/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1879663789/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (484014267/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (974198249/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1274079/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1279777/1048576) := imul_nn (1274079/1048576) (1279777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1247/1024) (2849/1048576) (by norm_num) hx3
  have hc3 : (3431851151/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (348285321/1000000000) := cos_encl2 _ (1247/1024) (isub (3431851151/10000000000) (348285321/1000000000) (imul_nn (3457345799/10000000000) (1728679281/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3186831/1250000000) (3186831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4686945231/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (939271251/1000000000) := sin_encl2 _ (1247/1024) (iadd (4686945231/5000000000) (939271251/1000000000) (imul_nn (1172910521/1250000000) (2345829701/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4696853/5000000000) (4696853/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1939317451/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1976603879/10000000000) := imul_nn (1939317451/10000000000) (1976603879/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (662140801/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1332648181/2500000000) := imul_nn (662140801/1250000000) (1332648181/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16945914497/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17013914191/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5068634539/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10201583969/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (803815/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (807449/524288) := imul_nn (803815/524288) (807449/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3147/2048) (1817/524288) (by norm_num) hx4
  have hc4 : (76761867/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376322099/10000000000) := cos_encl2 _ (3147/2048) (isub (76761867/2500000000) (376322099/10000000000) (imul_nn (341683757/10000000000) (34168581/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34636289/10000000000) (34636289/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9992916651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9995345001/10000000000) := sin_encl2 _ (3147/2048) (iadd (9992916651/10000000000) (9995345001/10000000000) (imul_nn (624631301/625000000) (2498540209/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-236833/2000000000) (236833/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (74711317/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (46032301/2500000000) := imul_nn (74711317/5000000000) (46032301/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (486298727/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4890584217/10000000000) := imul_nn (486298727/1000000000) (4890584217/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17095337131/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3439608679/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3750064087/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7546084093/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1866857/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1874839/1048576) := imul_nn (1866857/1048576) (1874839/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1827/1024) (3991/1048576) (by norm_num) hx5
  have hc5 : (-430975047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2080464061/10000000000) := cos_encl2 _ (1827/1024) (isub (-430975047/2000000000) (-2080464061/10000000000) (imul_py (-1058838659/5000000000) (-1058830989/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37197917/10000000000) (37197917/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (244126733/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1956252071/2000000000) := sin_encl2 _ (1827/1024) (iadd (244126733/250000000) (1956252071/2000000000) (imul_nn (4886564721/5000000000) (9773200233/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4030061/5000000000) (4030061/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-117469709/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-450809751/5000000000) := imul_px (-117469709/1250000000) (-450809751/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4231929359/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4265682909/10000000000) := imul_nn (4231929359/10000000000) (4265682909/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16155579459/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16296423893/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19232185707/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3871570219/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2078407/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2087225/1048576) := imul_nn (2078407/1048576) (2087225/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1017/512) (4409/1048576) (by norm_num) hx6
  have hc6 : (-4075234639/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3998260287/10000000000) := cos_encl2 _ (1017/512) (isub (-4075234639/10000000000) (-3998260287/10000000000) (imul_py (-2018382653/5000000000) (-201836481/500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38469333/10000000000) (38469333/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9131963287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1833198269/2000000000) := sin_encl2 _ (1017/512) (iadd (9131963287/10000000000) (1833198269/2000000000) (imul_nn (9148936877/10000000000) (1829803551/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1697359/1000000000) (1697359/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-808888319/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1576148153/10000000000) := imul_px (-808888319/5000000000) (-1576148153/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (719979493/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3638692731/10000000000) := imul_nn (719979493/2000000000) (3638692731/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14537802821/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (736013787/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5708020793/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11498271913/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1128615/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1133401/524288) := imul_nn (1128615/524288) (1133401/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2209/1024) (2393/524288) (by norm_num) hx7
  have hc7 : (-1392982283/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5495837663/10000000000) := cos_encl2 _ (2209/1024) (isub (-1392982283/2500000000) (-5495837663/10000000000) (imul_py (-276695611/500000000) (-221354183/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2376057/625000000) (2376057/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1660773893/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8354472937/10000000000) := sin_encl2 _ (2209/1024) (iadd (1660773893/2000000000) (8354472937/10000000000) (imul_nn (416456391/500000000) (4164607291/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5051671/2000000000) (5051671/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2042923491/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1999764689/10000000000) := imul_px (-2042923491/10000000000) (-1999764689/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1510760139/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3063131029/10000000000) := imul_nn (1510760139/5000000000) (3063131029/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1249487933/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12720511051/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (517072069/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5211934971/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2411957/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2422347/1048576) := imul_nn (2411957/1048576) (2422347/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4721/2048) (5195/1048576) (by norm_num) hx8
  have hc8 : (-6738040281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6664411211/10000000000) := cos_encl2 _ (4721/2048) (isub (-6738040281/10000000000) (-6664411211/10000000000) (imul_py (-1675316717/2500000000) (-418824039/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36773413/10000000000) (36773413/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (230911749/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7455667747/10000000000) := sin_encl2 _ (4721/2048) (iadd (230911749/312500000) (7455667747/10000000000) (imul_nn (742237631/1000000000) (1484493481/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16600171/5000000000) (16600171/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2306099437/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1131222663/5000000000) := imul_px (-2306099437/10000000000) (-1131222663/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1254244831/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1275853993/5000000000) := imul_nn (1254244831/5000000000) (1275853993/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10188779893/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (418322629/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3545261639/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28611382841/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (159297/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159999/65536) := imul_nn (159297/65536) (159999/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4989/2048) (351/65536) (by norm_num) hx9
  have hc9 : (-7647231921/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7577662021/10000000000) := cos_encl2 _ (4989/2048) (isub (-7647231921/10000000000) (-7577662021/10000000000) (imul_py (-7612501563/10000000000) (-7612392379/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17365179/5000000000) (17365179/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6443718943/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631338639/2500000000) := sin_encl2 _ (4989/2048) (iadd (6443718943/10000000000) (1631338639/2500000000) (imul_nn (3242245123/5000000000) (6484583253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40771303/10000000000) (40771303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2463049753/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-483956373/2000000000) := imul_px (-2463049753/10000000000) (-483956373/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (2057678767/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2101711193/10000000000) := imul_nn (2057678767/10000000000) (2101711193/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (386286507/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (401914193/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30419771879/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15356547017/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2682503/1048576) := imul_nn (2670969/1048576) (2682503/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1307/512) (5767/1048576) (by norm_num) hx10
  have hc10 : (-1669260047/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285080929/10000000000) := cos_encl2 _ (1307/512) (isub (-1669260047/2000000000) (-8285080929/10000000000) (imul_py (-8315753467/10000000000) (-8315627697/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1909173/625000000) (1909173/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5508300263/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (559985489/1000000000) := sin_encl2 _ (1307/512) (iadd (5508300263/10000000000) (559985489/1000000000) (imul_nn (222161423/400000000) (2777059789/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-2858457/625000000) (2858457/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2546063393/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1252377539/5000000000) := imul_px (-2546063393/10000000000) (-1252377539/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (208159449/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (106765761/625000000) := imul_nn (208159449/1250000000) (106765761/625000000) hp10 hs10 (by norm_num)
  have hS10 : (5179666747/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2766764391/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32085047471/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3242134621/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1390671/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1396657/524288) := imul_nn (1390671/524288) (1396657/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1361/512) (2993/524288) (by norm_num) hx11
  have hc11 : (-8880779211/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8827568847/10000000000) := cos_encl2 _ (1361/512) (isub (-8880779211/10000000000) (-8827568847/10000000000) (imul_py (-1106780771/1250000000) (-885410189/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-26533043/10000000000) (26533043/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (919441639/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (939675261/2000000000) := sin_encl2 _ (1361/512) (iadd (919441639/2000000000) (939675261/2000000000) (imul_nn (2323877191/5000000000) (2323915059/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-50546187/10000000000) (50546187/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-257918921/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-317478871/1250000000) := imul_px (-257918921/1000000000) (-317478871/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1322689399/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (136452007/1000000000) := imul_nn (1322689399/10000000000) (136452007/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (2600477537/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1496848907/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3340773687/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (844646657/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2882459/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2894949/1048576) := imul_nn (2882459/1048576) (2894949/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2821/1024) (6245/1048576) (by norm_num) hx12
  have hc12 : (-371360433/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4619461777/5000000000) := cos_encl2 _ (2821/1024) (isub (-371360433/400000000) (-4619461777/5000000000) (imul_py (-4630774659/5000000000) (-9261385061/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22461507/10000000000) (22461507/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3716206789/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30612733/80000000) := sin_encl2 _ (2821/1024) (iadd (3716206789/10000000000) (30612733/80000000) (imul_nn (3771365763/10000000000) (3771432651/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27579487/5000000000) (27579487/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-128900027/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2540696047/10000000000) := imul_px (-128900027/500000000) (-2540696047/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1021953677/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (132821841/1250000000) := imul_nn (1021953677/10000000000) (132821841/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (22476997/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (453001767/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34429690547/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2178027563/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (743709/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (746979/262144) := imul_nn (743709/262144) (746979/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5823/2048) (1635/262144) (by norm_num) hx13
  have hc13 : (-1197077027/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9539765887/10000000000) := cos_encl2 _ (5823/2048) (isub (-1197077027/1250000000) (-9539765887/10000000000) (imul_py (-1194785501/1250000000) (-1911619619/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1145763/625000000) (1145763/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1439790147/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (119954723/400000000) := sin_encl2 _ (5823/2048) (iadd (1439790147/5000000000) (119954723/400000000) (imul_nn (2939195599/10000000000) (293925277/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11923061/2000000000) (11923061/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-637933307/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2516570577/10000000000) := imul_px (-637933307/2500000000) (-2516570577/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (379813673/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (399531063/5000000000) := imul_nn (379813673/5000000000) (399531063/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2529256231/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-206356881/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35189317893/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17823751567/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (495740163/5000000000) (1225108487/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (38928182919/10000000000) (39602148013/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-8293132991/2500000000) (-32715417501/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6747131281/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8111838999/10000000000) := iadd (6747131281/10000000000) (8111838999/10000000000) (iadd (7983932649/2000000000) (81654513/20000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-561969119/2000000000) (-570705749/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-17266759331/10000000000) (-16907367581/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (4937577749/5000000000) (5193903819/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (927428587/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5108780837/10000000000) := isub (927428587/2500000000) (5108780837/10000000000) (isub (7048760993/5000000000) (2996787267/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6747131281/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (927428587/2500000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (33/64) (133/256) (711/640) (2235183/8388608) (6747131281/10000000000) (927428587/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (177/160) ≤ t) (h4 : t ≤ (711/640)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (711/640) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2 : (804041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (807735/1048576) := imul_nn (804041/1048576) (807735/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (787/1024) (1847/1048576) (by norm_num) hx2
  have hc2 : (7176905679/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1440280843/2000000000) := cos_encl2 _ (787/1024) (isub (7176905679/10000000000) (1440280843/2000000000) (imul_nn (718914937/1000000000) (1797290131/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12243691/10000000000) (12243691/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (867286879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6963632317/10000000000) := sin_encl2 _ (787/1024) (iadd (867286879/1250000000) (6963632317/10000000000) (imul_nn (3475479141/5000000000) (6950969067/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-50653/40000000) (50653/40000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2496529809/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (502368933/1000000000) := imul_nn (2496529809/5000000000) (502368933/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (120676383/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (607227499/1250000000) := imul_nn (120676383/250000000) (607227499/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7496529809/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1502368933/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (120676383/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (607227499/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3 : (1274079/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1279777/1048576) := imul_nn (1274079/1048576) (1279777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1247/1024) (2849/1048576) (by norm_num) hx3
  have hc3 : (3431851151/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (348285321/1000000000) := cos_encl2 _ (1247/1024) (isub (3431851151/10000000000) (348285321/1000000000) (imul_nn (3457345799/10000000000) (1728679281/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3186831/1250000000) (3186831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4686945231/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (939271251/1000000000) := sin_encl2 _ (1247/1024) (iadd (4686945231/5000000000) (939271251/1000000000) (imul_nn (1172910521/1250000000) (2345829701/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4696853/5000000000) (4696853/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1931012957/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (246017429/1250000000) := imul_nn (1931012957/10000000000) (246017429/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (659305399/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5307765429/10000000000) := imul_nn (659305399/1250000000) (5307765429/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (676962903/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8495914381/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (631343657/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10165585421/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (803815/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (807449/524288) := imul_nn (803815/524288) (807449/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3147/2048) (1817/524288) (by norm_num) hx4
  have hc4 : (76761867/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376322099/10000000000) := cos_encl2 _ (3147/2048) (isub (76761867/2500000000) (376322099/10000000000) (imul_nn (341683757/10000000000) (34168581/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34636289/10000000000) (34636289/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9992916651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9995345001/10000000000) := sin_encl2 _ (3147/2048) (iadd (9992916651/10000000000) (9995345001/10000000000) (imul_nn (624631301/625000000) (2498540209/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-236833/2000000000) (236833/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (37153917/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (183134791/10000000000) := imul_nn (37153917/2500000000) (183134791/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (483672441/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (486417199/1000000000) := imul_nn (483672441/1000000000) (486417199/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (17072688243/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17174963553/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7469111461/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15029757411/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5 : (1866857/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1874839/1048576) := imul_nn (1866857/1048576) (1874839/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1827/1024) (3991/1048576) (by norm_num) hx5
  have hc5 : (-430975047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2080464061/10000000000) := cos_encl2 _ (1827/1024) (isub (-430975047/2000000000) (-2080464061/10000000000) (imul_py (-1058838659/5000000000) (-1058830989/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37197917/10000000000) (37197917/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (244126733/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1956252071/2000000000) := sin_encl2 _ (1827/1024) (iadd (244126733/250000000) (1956252071/2000000000) (imul_nn (4886564721/5000000000) (9773200233/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4030061/5000000000) (4030061/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-93386803/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-895968951/10000000000) := imul_px (-93386803/1000000000) (-895968951/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4205407383/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1059737263/2500000000) := imul_nn (4205407383/10000000000) (1059737263/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (16138820213/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8139497301/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3828726061/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19268706463/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (2078407/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2087225/1048576) := imul_nn (2078407/1048576) (2087225/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1017/512) (4409/1048576) (by norm_num) hx6
  have hc6 : (-4075234639/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3998260287/10000000000) := cos_encl2 _ (1017/512) (isub (-4075234639/10000000000) (-3998260287/10000000000) (imul_py (-2018382653/5000000000) (-201836481/500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38469333/10000000000) (38469333/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9131963287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1833198269/2000000000) := sin_encl2 _ (1017/512) (iadd (9131963287/10000000000) (1833198269/2000000000) (imul_nn (9148936877/10000000000) (1829803551/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1697359/1000000000) (1697359/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-12550729/78125000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-782577463/5000000000) := imul_px (-12550729/78125000) (-782577463/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (893697277/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3613314347/10000000000) := imul_nn (893697277/2500000000) (3613314347/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14532326901/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3678459919/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22718419413/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2288202081/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7 : (1128615/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1133401/524288) := imul_nn (1128615/524288) (1133401/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2209/1024) (2393/524288) (by norm_num) hx7
  have hc7 : (-1392982283/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5495837663/10000000000) := cos_encl2 _ (2209/1024) (isub (-1392982283/2500000000) (-5495837663/10000000000) (imul_py (-276695611/500000000) (-221354183/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2376057/625000000) (2376057/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1660773893/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8354472937/10000000000) := sin_encl2 _ (2209/1024) (iadd (1660773893/2000000000) (8354472937/10000000000) (imul_nn (416456391/500000000) (4164607291/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5051671/2000000000) (5051671/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1013726837/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1984621439/10000000000) := imul_px (-1013726837/5000000000) (-1984621439/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1499319883/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3039935801/10000000000) := imul_nn (1499319883/5000000000) (3039935801/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12504873227/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12729218237/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25717059179/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25921956611/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp48 rp49 h1 h2
  have hx8 : (2411957/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2422347/1048576) := imul_nn (2411957/1048576) (2422347/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4721/2048) (5195/1048576) (by norm_num) hx8
  have hc8 : (-6738040281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6664411211/10000000000) := cos_encl2 _ (4721/2048) (isub (-6738040281/10000000000) (-6664411211/10000000000) (imul_py (-1675316717/2500000000) (-418824039/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36773413/10000000000) (36773413/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (230911749/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7455667747/10000000000) := sin_encl2 _ (4721/2048) (iadd (230911749/312500000) (7455667747/10000000000) (imul_nn (742237631/1000000000) (1484493481/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16600171/5000000000) (16600171/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2287443053/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1122071281/5000000000) := imul_px (-2287443053/10000000000) (-1122071281/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1244098223/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (158191539/625000000) := imul_nn (1244098223/5000000000) (158191539/625000000) hp8 hs8 (by norm_num)
  have hS8 : (5108715087/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (419403027/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (45128409/16000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5690604247/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp50 rp51 h1 h2
  have hx9 : (159297/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159999/65536) := imul_nn (159297/65536) (159999/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4989/2048) (351/65536) (by norm_num) hx9
  have hc9 : (-7647231921/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7577662021/10000000000) := cos_encl2 _ (4989/2048) (isub (-7647231921/10000000000) (-7577662021/10000000000) (imul_py (-7612501563/10000000000) (-7612392379/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17365179/5000000000) (17365179/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6443718943/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631338639/2500000000) := sin_encl2 _ (4989/2048) (iadd (6443718943/10000000000) (1631338639/2500000000) (imul_nn (3242245123/5000000000) (6484583253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40771303/10000000000) (40771303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1220999983/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-74971937/312500000) := imul_px (-1220999983/5000000000) (-74971937/312500000) hp9 hc9 (by norm_num)
  have hi9 : (1020046741/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2083749489/10000000000) := imul_nn (1020046741/5000000000) (2083749489/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (121491097/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8085973691/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30245349107/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7634192681/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2682503/1048576) := imul_nn (2670969/1048576) (2682503/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1307/512) (5767/1048576) (by norm_num) hx10
  have hc10 : (-1669260047/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285080929/10000000000) := cos_encl2 _ (1307/512) (isub (-1669260047/2000000000) (-8285080929/10000000000) (imul_py (-8315753467/10000000000) (-8315627697/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1909173/625000000) (1909173/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5508300263/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (559985489/1000000000) := sin_encl2 _ (1307/512) (iadd (5508300263/10000000000) (559985489/1000000000) (imul_nn (222161423/400000000) (2777059789/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-2858457/625000000) (2858457/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-157704091/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1241163663/5000000000) := imul_px (-157704091/625000000) (-1241163663/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1650364599/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1692956161/10000000000) := imul_nn (1650364599/10000000000) (1692956161/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (328260297/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1120729273/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15947856853/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6445945377/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp54 rp55 h1 h2
  have hx11 : (1390671/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1396657/524288) := imul_nn (1390671/524288) (1396657/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1361/512) (2993/524288) (by norm_num) hx11
  have hc11 : (-8880779211/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8827568847/10000000000) := cos_encl2 _ (1361/512) (isub (-8880779211/10000000000) (-8827568847/10000000000) (imul_py (-1106780771/1250000000) (-885410189/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-26533043/10000000000) (26533043/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (919441639/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (939675261/2000000000) := sin_encl2 _ (1361/512) (iadd (919441639/2000000000) (939675261/2000000000) (imul_nn (2323877191/5000000000) (2323915059/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-50546187/10000000000) (50546187/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2555143077/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-629038001/2500000000) := imul_px (-2555143077/10000000000) (-629038001/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (81897369/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (21121851/156250000) := imul_nn (81897369/625000000) (21121851/156250000) hp11 hs11 (by norm_num)
  have hS11 : (107880867/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3087494361/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3320607161/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33581525349/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp56 rp57 h1 h2
  have hx12 : (2882459/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2894949/1048576) := imul_nn (2882459/1048576) (2894949/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2821/1024) (6245/1048576) (by norm_num) hx12
  have hc12 : (-371360433/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4619461777/5000000000) := cos_encl2 _ (2821/1024) (isub (-371360433/400000000) (-4619461777/5000000000) (imul_py (-4630774659/5000000000) (-9261385061/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22461507/10000000000) (22461507/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3716206789/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30612733/80000000) := sin_encl2 _ (2821/1024) (iadd (3716206789/10000000000) (30612733/80000000) (imul_nn (3771365763/10000000000) (3771432651/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27579487/5000000000) (27579487/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-159568611/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2516153769/10000000000) := imul_px (-159568611/625000000) (-2516153769/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (126510243/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1052310553/10000000000) := imul_nn (126510243/1250000000) (1052310553/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (143923899/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (35708787/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17109076777/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17316917951/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-274511301/10000000000) (-68588733/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (37853832369/10000000000) (38476027073/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-478705833/156250000) (-7548461307/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (1735536939/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (1026699139/1250000000) := iadd (1735536939/2500000000) (1026699139/1250000000) (iadd (9394830267/2500000000) (1920371917/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (159215813/10000000000) (634723689/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-4160118961/2500000000) (-16307088803/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (379530729/312500000) (3156931659/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (191928899/500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (1026043241/2000000000) := isub (191928899/500000000) (1026043241/2000000000) (isub (2058288077/1250000000) (17275199533/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1735536939/2500000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (191928899/500000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (133/256) (67/128) (711/640) (4613725/16777216) (1735536939/2500000000) (191928899/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (711/640) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (711/640) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (100883/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100883/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (395/512) (237/131072) (by norm_num) hx2
  have hc2 : (7156147273/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3590686037/5000000000) := cos_encl2 _ (395/512) (isub (7156147273/10000000000) (3590686037/5000000000) (imul_nn (7168753813/10000000000) (3584382767/5000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-630327/500000000) (630327/500000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6959027479/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3492481761/5000000000) := sin_encl2 _ (395/512) (iadd (6959027479/10000000000) (3492481761/5000000000) (imul_nn (6971989801/10000000000) (17430003/25000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-6481161/5000000000) (6481161/5000000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2496058009/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (502329803/1000000000) := imul_nn (2496058009/5000000000) (502329803/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (4854605589/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (488591221/1000000000) := imul_nn (4854605589/10000000000) (488591221/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (7496058009/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1502329803/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4854605589/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (488591221/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (39993/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (40167/32768) := imul_nn (39993/32768) (40167/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2505/2048) (87/32768) (by norm_num) hx3
  have hc3 : (338193631/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3431872181/10000000000) := cos_encl2 _ (2505/2048) (isub (338193631/1000000000) (3431872181/10000000000) (imul_nn (3406898241/10000000000) (13627641/40000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-24961931/10000000000) (24961931/10000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4696337289/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9410798611/10000000000) := sin_encl2 _ (2505/2048) (iadd (4696337289/5000000000) (9410798611/10000000000) (imul_nn (376068801/400000000) (2350438291/2500000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-9045447/10000000000) (9045447/10000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1911110889/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (973835453/5000000000) := imul_nn (1911110889/10000000000) (973835453/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5307741193/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2670428513/5000000000) := imul_nn (5307741193/10000000000) (2670428513/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16903226907/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2121371117/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5081173391/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2556692309/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1614897/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1621967/1048576) := imul_nn (1614897/1048576) (1621967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3161/2048) (3535/1048576) (by norm_num) hx4
  have hc4 : (59914389/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (307058689/10000000000) := cos_encl2 _ (3161/2048) (isub (59914389/2500000000) (307058689/10000000000) (imul_nn (54671469/2000000000) (2733589/100000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-33699789/10000000000) (33699789/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4997642341/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997184607/10000000000) := sin_encl2 _ (3161/2048) (iadd (4997642341/5000000000) (9997184607/10000000000) (imul_nn (9996206241/10000000000) (1249532881/1250000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-921559/10000000000) (921559/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (4665111/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (6009583/400000000) := imul_nn (4665111/400000000) (6009583/400000000) hp4 hc4 (by norm_num)
  have hi4 : (4864139657/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4891484311/10000000000) := imul_nn (4864139657/10000000000) (4891484311/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8509927341/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17121208511/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15026486439/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15118253547/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (937419/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (941621/524288) := imul_nn (937419/524288) (941621/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1835/1024) (2101/524288) (by norm_num) hx5
  have hc5 : (-6978319/31250000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1077425193/5000000000) := cos_encl2 _ (1835/1024) (isub (-6978319/31250000) (-1077425193/5000000000) (imul_py (-1096982521/5000000000) (-68560857/312500000) pt61.1 hd5.1 (by norm_num)) (imul_px (-19548519/5000000000) (19548519/5000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2436871873/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9765149757/10000000000) := sin_encl2 _ (1835/1024) (iadd (2436871873/2500000000) (9765149757/10000000000) (imul_nn (1951255891/2000000000) (4878178897/5000000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-8791963/10000000000) (8791963/10000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-973855557/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-466928309/5000000000) := imul_px (-973855557/10000000000) (-466928309/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (528038731/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4258656953/10000000000) := imul_nn (528038731/1250000000) (4258656953/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (128367993/80000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16187351893/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19250796287/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (38753821/20000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (65219/32768) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (65501/32768) := imul_nn (65219/32768) (65501/32768) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4085/2048) (141/32768) (by norm_num) hx6
  have hc6 : (-1037947961/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-814661759/2000000000) := cos_encl2 _ (4085/2048) (isub (-1037947961/2500000000) (-814661759/2000000000) (imul_py (-4112569357/10000000000) (-2056265641/5000000000) pt62.1 hd6.1 (by norm_num)) (imul_px (-39222487/10000000000) (39222487/10000000000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (142147093/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1141611367/1250000000) := sin_encl2 _ (4085/2048) (iadd (142147093/156250000) (1141611367/1250000000) (imul_nn (36460441/40000000) (4557597319/5000000000) pt62.2 hd6.1 (by norm_num)) (imul_nx (-8848149/5000000000) (8848149/5000000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1648168129/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-100358307/625000000) := imul_px (-1648168129/10000000000) (-100358307/625000000) hp6 hc6 (by norm_num)
  have hi6 : (56035591/156250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (906388153/2500000000) := imul_nn (56035591/156250000) (906388153/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3599457749/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14581618981/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22837074111/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2875307889/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2266795/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2276693/1048576) := imul_nn (2266795/1048576) (2276693/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4437/2048) (4949/1048576) (by norm_num) hx7
  have hc7 : (-565001363/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785907887/5000000000) := cos_encl2 _ (4437/2048) (isub (-565001363/1000000000) (-2785907887/5000000000) (imul_py (-112218919/200000000) (-2805441727/5000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-244173/62500000) (244173/62500000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8250942501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1660799809/2000000000) := sin_encl2 _ (4437/2048) (iadd (8250942501/10000000000) (1660799809/2000000000) (imul_nn (331096987/400000000) (8277516871/10000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-13241087/5000000000) (13241087/5000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2071552831/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-405482153/2000000000) := imul_px (-2071552831/10000000000) (-405482153/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3002261799/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3044624997/10000000000) := imul_nn (3002261799/10000000000) (3044624997/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2465255633/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1569276027/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2583933591/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26047088109/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (302777/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (302777/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4741/2048) (647/131072) (by norm_num) hx8
  have hc8 : (-851218169/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6737034547/10000000000) := cos_encl2 _ (4741/2048) (isub (-851218169/1250000000) (-6737034547/10000000000) (imul_py (-6773431211/10000000000) (-423334293/625000000) pt64.1 hd8.1 (by norm_num)) (imul_px (-36314141/10000000000) (36314141/10000000000) pt64.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3661573847/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7390107593/10000000000) := sin_encl2 _ (4741/2048) (iadd (3661573847/5000000000) (7390107593/10000000000) (imul_nn (7356582829/10000000000) (3678336229/5000000000) pt64.2 hd8.1 (by norm_num)) (imul_nx (-6687027/2000000000) (6687027/2000000000) pt64.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-291330069/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-71471863/312500000) := imul_px (-291330069/1250000000) (-71471863/312500000) hp8 hc8 (by norm_num)
  have hi8 : (99442971/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2529269973/10000000000) := imul_nn (99442971/400000000) (2529269973/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9995637613/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (51335543/50000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5665082037/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14288179041/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (39993/16384) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (40167/16384) := imul_nn (39993/16384) (40167/16384) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2505/1024) (87/16384) (by norm_num) hx9
  have hc9 : (-3856304867/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7644467031/10000000000) := cos_encl2 _ (2505/1024) (isub (-3856304867/5000000000) (-7644467031/10000000000) (imul_py (-7678592511/10000000000) (-3839242127/5000000000) pt65.1 hd9.1 (by norm_num)) (imul_px (-34017223/10000000000) (34017223/10000000000) pt65.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1591330437/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (322347981/500000000) := sin_encl2 _ (2505/1024) (iadd (1591330437/2500000000) (322347981/500000000) (imul_nn (256243821/400000000) (6406185843/10000000000) pt65.2 hd9.1 (by norm_num)) (imul_nx (-40773777/10000000000) (40773777/10000000000) pt65.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2484106889/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2441114771/10000000000) := imul_px (-2484106889/10000000000) (-2441114771/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1016322059/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (519115363/2500000000) := imul_nn (1016322059/5000000000) (519115363/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1877882681/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7825993829/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30358054303/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15326409767/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1341143/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1346857/524288) := imul_nn (1341143/524288) (1346857/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2625/1024) (2857/524288) (by norm_num) hx10
  have hc10 : (-52529459/62500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1043129257/1250000000) := cos_encl2 _ (2625/1024) (isub (-52529459/62500000) (-1043129257/1250000000) (imul_py (-4187467961/5000000000) (-4187405787/5000000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-14888759/5000000000) (14888759/5000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2709376413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1102021791/2000000000) := sin_encl2 _ (2625/1024) (iadd (2709376413/5000000000) (1102021791/2000000000) (imul_nn (5464390323/10000000000) (2732235729/5000000000) pt66.2 hd10.1 (by norm_num)) (imul_nx (-45637497/10000000000) (45637497/10000000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-160242657/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-100915207/400000000) := imul_px (-160242657/625000000) (-100915207/400000000) hp10 hc10 (by norm_num)
  have hi10 : (163820351/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (336174983/2000000000) := imul_nn (163820351/1000000000) (336174983/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1236912053/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2651556827/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31996257813/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32333694449/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2793107/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2805101/1048576) := imul_nn (2793107/1048576) (2805101/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5467/2048) (5997/1048576) (by norm_num) hx11
  have hc11 : (-8931895459/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1109965867/1250000000) := cos_encl2 _ (5467/2048) (isub (-8931895459/10000000000) (-1109965867/1250000000) (imul_py (-1113235503/1250000000) (-8905738371/10000000000) pt67.1 hd11.1 (by norm_num)) (imul_px (-5202287/2000000000) (5202287/2000000000) pt67.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2248546497/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2299518087/5000000000) := sin_encl2 _ (5467/2048) (iadd (2248546497/5000000000) (2299518087/5000000000) (imul_nn (4441433/9765625) (284256361/625000000) pt67.2 hd11.1 (by norm_num)) (imul_nx (-25467199/5000000000) (25467199/5000000000) pt67.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1297017291/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2554837673/10000000000) := imul_px (-1297017291/5000000000) (-2554837673/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (51755387/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1335669337/10000000000) := imul_nn (51755387/400000000) (1335669337/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (235361363/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2748275981/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4161267811/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16834681893/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2894673/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2907311/1048576) := imul_nn (2894673/1048576) (2907311/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2833/1024) (6319/1048576) (by norm_num) hx12
  have hc12 : (-1865436183/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4641433911/5000000000) := cos_encl2 _ (2833/1024) (isub (-1865436183/2000000000) (-4641433911/5000000000) (imul_py (-186102177/200000000) (-9304939887/10000000000) pt68.1 hd12.1 (by norm_num)) (imul_px (-4414413/2000000000) (4414413/2000000000) pt68.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (721300161/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3718717473/10000000000) := sin_encl2 _ (2833/1024) (iadd (721300161/2000000000) (3718717473/10000000000) (imul_nn (732515177/2000000000) (3662642393/10000000000) pt68.2 hd12.1 (by norm_num)) (imul_nx (-1401877/250000000) (1401877/250000000) pt68.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2589988087/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2552780683/10000000000) := imul_px (-2589988087/10000000000) (-2552780683/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (7934277/80000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1032620043/10000000000) := imul_nn (7934277/80000000) (1032620043/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-236374457/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (97747649/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34281927113/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34701983829/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2987829/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3000523/1048576) := imul_nn (2987829/1048576) (3000523/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (731/256) (6347/1048576) (by norm_num) hx13
  have hc13 : (-4805267091/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1197023891/1250000000) := cos_encl2 _ (731/256) (isub (-4805267091/5000000000) (-1197023891/1250000000) (imul_py (-299795329/312500000) (-4796637391/5000000000) pt69.1 hd13.1 (by norm_num)) (imul_px (-8541827/5000000000) (8541827/5000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (110569513/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (720106821/2500000000) := sin_encl2 _ (731/256) (iadd (110569513/400000000) (720106821/2500000000) (imul_nn (1411153351/5000000000) (2822358407/10000000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-58068877/10000000000) (58068877/10000000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-102430833/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2526179481/10000000000) := imul_px (-102430833/400000000) (-2526179481/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (9115003/125000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (153500607/2000000000) := imul_nn (9115003/125000000) (153500607/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1398572641/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2330684183/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35011127353/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2216842929/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp71 rp72 h1 h2
  have hx14 : (192137/65536) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (192951/65536) := imul_nn (192137/65536) (192951/65536) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6017/2048) (407/65536) (by norm_num) hx14
  have hc14 : (-4902999333/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9780695173/10000000000) := cos_encl2 _ (6017/2048) (isub (-4902999333/5000000000) (-9780695173/10000000000) (imul_py (-9793441349/10000000000) (-979325249/1000000000) pt70.1 hd14.1 (by norm_num)) (imul_px (-12557317/10000000000) (12557317/10000000000) pt70.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1961146107/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2082826051/10000000000) := sin_encl2 _ (6017/2048) (iadd (1961146107/10000000000) (2082826051/10000000000) (imul_nn (1010983291/5000000000) (252750697/1250000000) pt70.2 hd14.1 (by norm_num)) (imul_nx (-2432819/400000000) (2432819/400000000) pt70.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1257447519/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1241338283/5000000000) := imul_px (-1257447519/5000000000) (-1241338283/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (12445157/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (534171897/10000000000) := imul_nn (12445157/250000000) (534171897/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8300063/15625000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4813360749/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35508933633/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36003658761/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (1156334711/5000000000) (257301953/1000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (39448205957/10000000000) (20083290903/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-8802132633/2500000000) (-8689367981/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6552344847/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (1995532353/2500000000) := iadd (6552344847/10000000000) (1995532353/2500000000) (iadd (41760875379/10000000000) (5342450167/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2963122491/5000000000) (-5347342957/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-17439272213/10000000000) (-4265233239/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (87116099/125000000) (3739203279/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (457035177/1250000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (640330167/1250000000) := isub (457035177/1250000000) (640330167/1250000000) (isub (5567343987/5000000000) (1511491157/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6552344847/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (457035177/1250000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (33/64) (133/256) (357/320) (268923/1048576) (6552344847/10000000000) (457035177/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (711/640) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (711/640) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2 : (100883/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100883/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (395/512) (237/131072) (by norm_num) hx2
  have hc2 : (7156147273/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3590686037/5000000000) := cos_encl2 _ (395/512) (isub (7156147273/10000000000) (3590686037/5000000000) (imul_nn (7168753813/10000000000) (3584382767/5000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-630327/500000000) (630327/500000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6959027479/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3492481761/5000000000) := sin_encl2 _ (395/512) (iadd (6959027479/10000000000) (3492481761/5000000000) (imul_nn (6971989801/10000000000) (17430003/25000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-6481161/5000000000) (6481161/5000000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (995723549/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5009714937/10000000000) := imul_nn (995723549/2000000000) (5009714937/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4841479133/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4872700611/10000000000) := imul_nn (4841479133/10000000000) (4872700611/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2995723549/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15009714937/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4841479133/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4872700611/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3 : (39993/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (40167/32768) := imul_nn (39993/32768) (40167/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2505/2048) (87/32768) (by norm_num) hx3
  have hc3 : (338193631/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3431872181/10000000000) := cos_encl2 _ (2505/2048) (isub (338193631/1000000000) (3431872181/10000000000) (imul_nn (3406898241/10000000000) (13627641/40000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-24961931/10000000000) (24961931/10000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4696337289/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9410798611/10000000000) := sin_encl2 _ (2505/2048) (iadd (4696337289/5000000000) (9410798611/10000000000) (imul_nn (376068801/400000000) (2350438291/2500000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-9045447/10000000000) (9045447/10000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (95146359/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1939330359/10000000000) := imul_nn (95146359/500000000) (1939330359/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5285012523/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (332374111/625000000) := imul_nn (5285012523/10000000000) (332374111/625000000) hp3 hs3 (by norm_num)
  have hS3 : (675261797/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1059315331/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1265811457/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10190686387/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (1614897/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1621967/1048576) := imul_nn (1614897/1048576) (1621967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3161/2048) (3535/1048576) (by norm_num) hx4
  have hc4 : (59914389/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (307058689/10000000000) := cos_encl2 _ (3161/2048) (isub (59914389/2500000000) (307058689/10000000000) (imul_nn (54671469/2000000000) (2733589/100000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-33699789/10000000000) (33699789/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4997642341/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997184607/10000000000) := sin_encl2 _ (3161/2048) (iadd (4997642341/5000000000) (9997184607/10000000000) (imul_nn (9996206241/10000000000) (1249532881/1250000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-921559/10000000000) (921559/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (724987/62500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (149428187/10000000000) := imul_nn (724987/62500000) (149428187/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4837870573/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4865067223/10000000000) := imul_nn (4837870573/10000000000) (4865067223/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3399508569/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17098473483/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14964362229/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1505575361/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5 : (937419/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (941621/524288) := imul_nn (937419/524288) (941621/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1835/1024) (2101/524288) (by norm_num) hx5
  have hc5 : (-6978319/31250000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1077425193/5000000000) := cos_encl2 _ (1835/1024) (isub (-6978319/31250000) (-1077425193/5000000000) (imul_py (-1096982521/5000000000) (-68560857/312500000) pt61.1 hd5.1 (by norm_num)) (imul_px (-19548519/5000000000) (19548519/5000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2436871873/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9765149757/10000000000) := sin_encl2 _ (1835/1024) (iadd (2436871873/2500000000) (9765149757/10000000000) (imul_nn (1951255891/2000000000) (4878178897/5000000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-8791963/10000000000) (8791963/10000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-967752217/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-464002017/5000000000) := imul_px (-967752217/10000000000) (-464002017/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (524729453/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4231967129/10000000000) := imul_nn (524729453/1250000000) (4231967129/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4007447657/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16170469449/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19162197853/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19287720739/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (65219/32768) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (65501/32768) := imul_nn (65219/32768) (65501/32768) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4085/2048) (141/32768) (by norm_num) hx6
  have hc6 : (-1037947961/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-814661759/2000000000) := cos_encl2 _ (4085/2048) (isub (-1037947961/2500000000) (-814661759/2000000000) (imul_py (-4112569357/10000000000) (-2056265641/5000000000) pt62.1 hd6.1 (by norm_num)) (imul_px (-39222487/10000000000) (39222487/10000000000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (142147093/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1141611367/1250000000) := sin_encl2 _ (4085/2048) (iadd (142147093/156250000) (1141611367/1250000000) (imul_nn (36460441/40000000) (4557597319/5000000000) pt62.2 hd6.1 (by norm_num)) (imul_nx (-8848149/5000000000) (8848149/5000000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-327334567/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1594533339/10000000000) := imul_px (-327334567/2000000000) (-1594533339/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (178063223/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (28802127/80000000) := imul_nn (178063223/500000000) (28802127/80000000) hp6 hs6 (by norm_num)
  have hS6 : (14393117793/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1457593611/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22723462313/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11443993307/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7 : (2266795/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2276693/1048576) := imul_nn (2266795/1048576) (2276693/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4437/2048) (4949/1048576) (by norm_num) hx7
  have hc7 : (-565001363/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785907887/5000000000) := cos_encl2 _ (4437/2048) (isub (-565001363/1000000000) (-2785907887/5000000000) (imul_py (-112218919/200000000) (-2805441727/5000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-244173/62500000) (244173/62500000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8250942501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1660799809/2000000000) := sin_encl2 _ (4437/2048) (iadd (8250942501/10000000000) (1660799809/2000000000) (imul_nn (331096987/400000000) (8277516871/10000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-13241087/5000000000) (13241087/5000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1027933111/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-503014541/2500000000) := imul_px (-1027933111/5000000000) (-503014541/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2979527123/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (188848119/625000000) := imul_nn (2979527123/10000000000) (188848119/625000000) hp7 hs7 (by norm_num)
  have hS7 : (12337251571/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6281938973/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6425747359/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12954778259/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp48 rp49 h1 h2
  have hx8 : (302777/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (302777/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4741/2048) (647/131072) (by norm_num) hx8
  have hc8 : (-851218169/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6737034547/10000000000) := cos_encl2 _ (4741/2048) (isub (-851218169/1250000000) (-6737034547/10000000000) (imul_py (-6773431211/10000000000) (-423334293/625000000) pt64.1 hd8.1 (by norm_num)) (imul_px (-36314141/10000000000) (36314141/10000000000) pt64.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3661573847/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7390107593/10000000000) := sin_encl2 _ (4741/2048) (iadd (3661573847/5000000000) (7390107593/10000000000) (imul_nn (7356582829/10000000000) (3678336229/5000000000) pt64.2 hd8.1 (by norm_num)) (imul_nx (-6687027/2000000000) (6687027/2000000000) pt64.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-231178563/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-567149351/2500000000) := imul_px (-231178563/1000000000) (-567149351/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (493192479/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (501761627/2000000000) := imul_nn (493192479/2000000000) (501761627/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (10025465941/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5147640271/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28168951831/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28418364653/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp50 rp51 h1 h2
  have hx9 : (39993/16384) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (40167/16384) := imul_nn (39993/16384) (40167/16384) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2505/1024) (87/16384) (by norm_num) hx9
  have hc9 : (-3856304867/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7644467031/10000000000) := cos_encl2 _ (2505/1024) (isub (-3856304867/5000000000) (-7644467031/10000000000) (imul_py (-7678592511/10000000000) (-3839242127/5000000000) pt65.1 hd9.1 (by norm_num)) (imul_px (-34017223/10000000000) (34017223/10000000000) pt65.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1591330437/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (322347981/500000000) := sin_encl2 _ (2505/1024) (iadd (1591330437/2500000000) (322347981/500000000) (imul_nn (256243821/400000000) (6406185843/10000000000) pt65.2 hd9.1 (by norm_num)) (imul_nx (-40773777/10000000000) (40773777/10000000000) pt65.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-307859643/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-96810103/400000000) := imul_px (-307859643/1250000000) (-96810103/400000000) hp9 hc9 (by norm_num)
  have hi9 : (125954549/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1029357769/5000000000) := imul_nn (125954549/625000000) (1029357769/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (7562588797/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7875027967/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6036844923/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30477080191/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10 : (1341143/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1346857/524288) := imul_nn (1341143/524288) (1346857/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2625/1024) (2857/524288) (by norm_num) hx10
  have hc10 : (-52529459/62500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1043129257/1250000000) := cos_encl2 _ (2625/1024) (isub (-52529459/62500000) (-1043129257/1250000000) (imul_py (-4187467961/5000000000) (-4187405787/5000000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-14888759/5000000000) (14888759/5000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2709376413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1102021791/2000000000) := sin_encl2 _ (2625/1024) (iadd (2709376413/5000000000) (1102021791/2000000000) (imul_nn (5464390323/10000000000) (2732235729/5000000000) pt66.2 hd10.1 (by norm_num)) (imul_nx (-45637497/10000000000) (45637497/10000000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-127046251/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-250029013/1000000000) := imul_px (-127046251/500000000) (-250029013/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1623534921/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1665824041/10000000000) := imul_nn (1623534921/10000000000) (1665824041/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5021663777/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5374737837/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1987984971/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4017863029/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp54 rp55 h1 h2
  have hx11 : (2793107/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2805101/1048576) := imul_nn (2793107/1048576) (2805101/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5467/2048) (5997/1048576) (by norm_num) hx11
  have hc11 : (-8931895459/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1109965867/1250000000) := cos_encl2 _ (5467/2048) (isub (-8931895459/10000000000) (-1109965867/1250000000) (imul_py (-1113235503/1250000000) (-8905738371/10000000000) pt67.1 hd11.1 (by norm_num)) (imul_px (-5202287/2000000000) (5202287/2000000000) pt67.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2248546497/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2299518087/5000000000) := sin_encl2 _ (5467/2048) (iadd (2248546497/5000000000) (2299518087/5000000000) (imul_nn (4441433/9765625) (284256361/625000000) pt67.2 hd11.1 (by norm_num)) (imul_nx (-25467199/5000000000) (25467199/5000000000) pt67.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-642462511/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1265509401/5000000000) := imul_px (-642462511/2500000000) (-1265509401/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1281821727/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1323216709/10000000000) := imul_nn (1281821727/10000000000) (1323216709/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2451813733/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (568743807/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33089581263/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33466120941/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp56 rp57 h1 h2
  have hx12 : (2894673/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2907311/1048576) := imul_nn (2894673/1048576) (2907311/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2833/1024) (6319/1048576) (by norm_num) hx12
  have hc12 : (-1865436183/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4641433911/5000000000) := cos_encl2 _ (2833/1024) (isub (-1865436183/2000000000) (-4641433911/5000000000) (imul_py (-186102177/200000000) (-9304939887/10000000000) pt68.1 hd12.1 (by norm_num)) (imul_px (-4414413/2000000000) (4414413/2000000000) pt68.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (721300161/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3718717473/10000000000) := sin_encl2 _ (2833/1024) (iadd (721300161/2000000000) (3718717473/10000000000) (imul_nn (732515177/2000000000) (3662642393/10000000000) pt68.2 hd12.1 (by norm_num)) (imul_nx (-1401877/250000000) (1401877/250000000) pt68.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1282484763/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2528121671/10000000000) := imul_px (-1282484763/5000000000) (-2528121671/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (245551079/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (511322611/5000000000) := imul_nn (245551079/2500000000) (511322611/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-113155793/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (78899341/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34071785579/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34488766163/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13 : (2987829/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3000523/1048576) := imul_nn (2987829/1048576) (3000523/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (731/256) (6347/1048576) (by norm_num) hx13
  have hc13 : (-4805267091/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1197023891/1250000000) := cos_encl2 _ (731/256) (isub (-4805267091/5000000000) (-1197023891/1250000000) (imul_py (-299795329/312500000) (-4796637391/5000000000) pt69.1 hd13.1 (by norm_num)) (imul_px (-8541827/5000000000) (8541827/5000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (110569513/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (720106821/2500000000) := sin_encl2 _ (731/256) (iadd (110569513/400000000) (720106821/2500000000) (imul_nn (1411153351/5000000000) (2822358407/10000000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-58068877/10000000000) (58068877/10000000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2535241973/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-625248821/2500000000) := imul_px (-2535241973/10000000000) (-625248821/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (721930637/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (759851639/10000000000) := imul_nn (721930637/10000000000) (759851639/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1324198883/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-13658737/62500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4349214527/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17624308901/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (130184837/1250000000) (254494473/2000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (9663411027/2500000000) (9831059809/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-32958145649/10000000000) (-8128234673/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1347395431/2000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8083772909/10000000000) := iadd (1347395431/2000000000) (8083772909/10000000000) (iadd (9923780701/2500000000) (40596711601/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1477309379/5000000000) (-2427840501/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3387171867/2000000000) (-518168137/312500000) hM hI13 (by norm_num)
  have f3 := icmul (9385098281/10000000000) (9878071307/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3748690319/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5122920553/10000000000) := isub (3748690319/10000000000) (5122920553/10000000000) (isub (6813380813/5000000000) (7254009417/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1347395431/2000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3748690319/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (133/256) (67/128) (357/320) (553225/2097152) (1347395431/2000000000) (3748690319/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (177/160) ≤ t) (h4 : t ≤ (711/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (711/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp75 rp76 h1 h2
  have hx2 : (804041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (807735/1048576) := imul_nn (804041/1048576) (807735/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (787/1024) (1847/1048576) (by norm_num) hx2
  have hc2 : (7176905679/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1440280843/2000000000) := cos_encl2 _ (787/1024) (isub (7176905679/10000000000) (1440280843/2000000000) (imul_nn (718914937/1000000000) (1797290131/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12243691/10000000000) (12243691/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (867286879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6963632317/10000000000) := sin_encl2 _ (787/1024) (iadd (867286879/1250000000) (6963632317/10000000000) (imul_nn (3475479141/5000000000) (6950969067/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-50653/40000000) (50653/40000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4966094273/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5010105691/10000000000) := imul_nn (4966094273/10000000000) (5010105691/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1200246623/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4844684851/10000000000) := imul_nn (1200246623/2500000000) (4844684851/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14966094273/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15010105691/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1200246623/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4844684851/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp77 rp78 h1 h2
  have hx3 : (1274079/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1279777/1048576) := imul_nn (1274079/1048576) (1279777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1247/1024) (2849/1048576) (by norm_num) hx3
  have hc3 : (3431851151/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (348285321/1000000000) := cos_encl2 _ (1247/1024) (isub (3431851151/10000000000) (348285321/1000000000) (imul_nn (3457345799/10000000000) (1728679281/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3186831/1250000000) (3186831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4686945231/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (939271251/1000000000) := sin_encl2 _ (1247/1024) (iadd (4686945231/5000000000) (939271251/1000000000) (imul_nn (1172910521/1250000000) (2345829701/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4696853/5000000000) (4696853/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (478627533/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1959711521/10000000000) := imul_nn (478627533/2500000000) (1959711521/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5229366741/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5285036667/10000000000) := imul_nn (5229366741/10000000000) (5285036667/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3376120881/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4242454303/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10030353233/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5064860759/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4 : (803815/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (807449/524288) := imul_nn (803815/524288) (807449/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3147/2048) (1817/524288) (by norm_num) hx4
  have hc4 : (76761867/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376322099/10000000000) := cos_encl2 _ (3147/2048) (isub (76761867/2500000000) (376322099/10000000000) (imul_nn (341683757/10000000000) (34168581/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34636289/10000000000) (34636289/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9992916651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9995345001/10000000000) := sin_encl2 _ (3147/2048) (iadd (9992916651/10000000000) (9995345001/10000000000) (imul_nn (624631301/625000000) (2498540209/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-236833/2000000000) (236833/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1148553/78125000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (182145761/10000000000) := imul_nn (1148553/78125000) (182145761/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (478462337/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1209475687/2500000000) := imul_nn (478462337/1000000000) (1209475687/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (17027619189/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17151962973/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14814976603/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7483812133/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5 : (1866857/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1874839/1048576) := imul_nn (1866857/1048576) (1874839/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1827/1024) (3991/1048576) (by norm_num) hx5
  have hc5 : (-430975047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2080464061/10000000000) := cos_encl2 _ (1827/1024) (isub (-430975047/2000000000) (-2080464061/10000000000) (imul_py (-1058838659/5000000000) (-1058830989/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37197917/10000000000) (37197917/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (244126733/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1956252071/2000000000) := sin_encl2 _ (1827/1024) (iadd (244126733/250000000) (1956252071/2000000000) (imul_nn (4886564721/5000000000) (9773200233/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4030061/5000000000) (4030061/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-464007689/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-884773751/10000000000) := imul_px (-464007689/5000000000) (-884773751/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4152860497/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2106191551/5000000000) := imul_nn (4152860497/10000000000) (2106191551/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16099603811/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8133594611/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (189678371/100000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2397500921/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp83 rp84 h1 h2
  have hx6 : (2078407/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2087225/1048576) := imul_nn (2078407/1048576) (2087225/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1017/512) (4409/1048576) (by norm_num) hx6
  have hc6 : (-4075234639/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3998260287/10000000000) := cos_encl2 _ (1017/512) (isub (-4075234639/10000000000) (-3998260287/10000000000) (imul_py (-2018382653/5000000000) (-201836481/500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38469333/10000000000) (38469333/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9131963287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1833198269/2000000000) := sin_encl2 _ (1017/512) (iadd (9131963287/10000000000) (1833198269/2000000000) (imul_nn (9148936877/10000000000) (1829803551/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1697359/1000000000) (1697359/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1595288443/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-308679689/2000000000) := imul_px (-1595288443/10000000000) (-308679689/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (70501953/200000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (358811243/1000000000) := imul_nn (70501953/200000000) (358811243/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1813039421/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14723790777/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (89971739/40000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11384059899/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7 : (1128615/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1133401/524288) := imul_nn (1128615/524288) (1133401/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2209/1024) (2393/524288) (by norm_num) hx7
  have hc7 : (-1392982283/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5495837663/10000000000) := cos_encl2 _ (2209/1024) (isub (-1392982283/2500000000) (-5495837663/10000000000) (imul_py (-276695611/500000000) (-221354183/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2376057/625000000) (2376057/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1660773893/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8354472937/10000000000) := sin_encl2 _ (2209/1024) (iadd (1660773893/2000000000) (8354472937/10000000000) (imul_nn (416456391/500000000) (4164607291/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5051671/2000000000) (5051671/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2012100761/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1954678567/10000000000) := imul_px (-2012100761/10000000000) (-1954678567/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1476698973/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3016915857/10000000000) := imul_nn (1476698973/5000000000) (3016915857/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12492214607/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1276911221/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3180791587/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5157007131/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp87 rp88 h1 h2
  have hx8 : (2411957/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2422347/1048576) := imul_nn (2411957/1048576) (2422347/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4721/2048) (5195/1048576) (by norm_num) hx8
  have hc8 : (-6738040281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6664411211/10000000000) := cos_encl2 _ (4721/2048) (isub (-6738040281/10000000000) (-6664411211/10000000000) (imul_py (-1675316717/2500000000) (-418824039/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36773413/10000000000) (36773413/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (230911749/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7455667747/10000000000) := sin_encl2 _ (4721/2048) (iadd (230911749/312500000) (7455667747/10000000000) (imul_nn (742237631/1000000000) (1484493481/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16600171/5000000000) (16600171/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2268938079/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-44159591/200000000) := imul_px (-2268938079/10000000000) (-44159591/200000000) hp8 hc8 (by norm_num)
  have hi8 : (612025163/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2510588799/10000000000) := imul_nn (612025163/2500000000) (2510588799/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (638954783/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (528056633/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6973608337/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14147812227/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9 : (159297/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159999/65536) := imul_nn (159297/65536) (159999/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4989/2048) (351/65536) (by norm_num) hx9
  have hc9 : (-7647231921/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7577662021/10000000000) := cos_encl2 _ (4989/2048) (isub (-7647231921/10000000000) (-7577662021/10000000000) (imul_py (-7612501563/10000000000) (-7612392379/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17365179/5000000000) (17365179/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6443718943/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631338639/2500000000) := sin_encl2 _ (4989/2048) (iadd (6443718943/10000000000) (1631338639/2500000000) (imul_nn (3242245123/5000000000) (6484583253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40771303/10000000000) (40771303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-96845209/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-589567667/2500000000) := imul_px (-96845209/400000000) (-589567667/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1002686141/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (258242677/1250000000) := imul_nn (1002686141/5000000000) (258242677/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (7802146303/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1025357749/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2989980563/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3036156587/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp91 rp92 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2682503/1048576) := imul_nn (2670969/1048576) (2682503/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1307/512) (5767/1048576) (by norm_num) hx10
  have hc10 : (-1669260047/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285080929/10000000000) := cos_encl2 _ (1307/512) (isub (-1669260047/2000000000) (-8285080929/10000000000) (imul_py (-8315753467/10000000000) (-8315627697/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1909173/625000000) (1909173/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5508300263/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (559985489/1000000000) := sin_encl2 _ (1307/512) (iadd (5508300263/10000000000) (559985489/1000000000) (imul_nn (222161423/400000000) (2777059789/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-2858457/625000000) (2858457/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-156291999/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-97522873/400000000) := imul_px (-156291999/625000000) (-97522873/400000000) hp10 hc10 (by norm_num)
  have hi10 : (20261769/125000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1677797329/10000000000) := imul_nn (20261769/125000000) (1677797329/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5301474319/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5764790167/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (630414943/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32039363199/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp93 rp94 h1 h2
  have hx11 : (1390671/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1396657/524288) := imul_nn (1390671/524288) (1396657/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1361/512) (2993/524288) (by norm_num) hx11
  have hc11 : (-8880779211/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8827568847/10000000000) := cos_encl2 _ (1361/512) (isub (-8880779211/10000000000) (-8827568847/10000000000) (imul_py (-1106780771/1250000000) (-885410189/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-26533043/10000000000) (26533043/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (919441639/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (939675261/2000000000) := sin_encl2 _ (1361/512) (iadd (919441639/2000000000) (939675261/2000000000) (imul_nn (2323877191/5000000000) (2323915059/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-50546187/10000000000) (50546187/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2531321383/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1234727207/5000000000) := imul_px (-2531321383/10000000000) (-1234727207/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (643019401/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (334798899/2500000000) := imul_nn (643019401/5000000000) (334798899/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (346269117/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3295335753/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1025212061/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6675711759/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp95 rp96 h1 h2
  have hx12 : (2882459/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2894949/1048576) := imul_nn (2882459/1048576) (2894949/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2821/1024) (6245/1048576) (by norm_num) hx12
  have hc12 : (-371360433/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4619461777/5000000000) := cos_encl2 _ (2821/1024) (isub (-371360433/400000000) (-4619461777/5000000000) (imul_py (-4630774659/5000000000) (-9261385061/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22461507/10000000000) (22461507/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3716206789/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30612733/80000000) := sin_encl2 _ (2821/1024) (iadd (3716206789/10000000000) (30612733/80000000) (imul_nn (3771365763/10000000000) (3771432651/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27579487/5000000000) (27579487/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2528435727/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-123388897/500000000) := imul_px (-2528435727/10000000000) (-123388897/500000000) hp12 hc12 (by norm_num)
  have hi12 : (496311777/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (208429119/2000000000) := imul_nn (496311777/5000000000) (208429119/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (241717209/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (827557813/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16899704753/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3442070439/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp97 rp98 h1 h2
  have hx13 : (743709/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (746979/262144) := imul_nn (743709/262144) (746979/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5823/2048) (1635/262144) (by norm_num) hx13
  have hc13 : (-1197077027/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9539765887/10000000000) := cos_encl2 _ (5823/2048) (isub (-1197077027/1250000000) (-9539765887/10000000000) (imul_py (-1194785501/1250000000) (-1911619619/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1145763/625000000) (1145763/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1439790147/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (119954723/400000000) := sin_encl2 _ (5823/2048) (iadd (1439790147/5000000000) (119954723/400000000) (imul_nn (2939195599/10000000000) (293925277/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11923061/2000000000) (11923061/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2501109159/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2442053097/10000000000) := imul_px (-2501109159/10000000000) (-2442053097/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (737134229/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (39160473/500000000) := imul_nn (737134229/10000000000) (39160473/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-45187839/200000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-403623821/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6907308747/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (704078277/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp100 rp101 h1 h2
  have hx14 : (382659/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (384317/131072) := imul_nn (382659/131072) (384317/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (749/256) (829/131072) (by norm_num) hx14
  have hc14 : (-4890786741/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9754290379/10000000000) := cos_encl2 _ (749/256) (isub (-4890786741/5000000000) (-9754290379/10000000000) (imul_py (-4884014809/5000000000) (-9767834243/10000000000) pt99.1 hd14.1 (by norm_num)) (imul_px (-1692983/1250000000) (1692983/1250000000) pt99.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (259947181/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (550795331/2500000000) := sin_encl2 _ (749/256) (iadd (259947181/1250000000) (550795331/2500000000) (imul_nn (214135797/1000000000) (1070700401/5000000000) pt99.2 hd14.1 (by norm_num)) (imul_nx (-30890261/5000000000) (30890261/5000000000) pt99.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-245743813/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-480114561/2000000000) := imul_px (-245743813/1000000000) (-480114561/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (63974119/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (138377067/2500000000) := imul_nn (63974119/1250000000) (138377067/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-7370047/15625000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4015068089/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35048336687/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (17878711059/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp103 rp104 h1 h2
  have hx15 : (3140937/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3154615/1048576) := imul_nn (3140937/1048576) (3154615/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1537/512) (6839/1048576) (by norm_num) hx15
  have hc15 : (-9911740303/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1236671717/1250000000) := cos_encl2 _ (1537/512) (isub (-9911740303/10000000000) (-1236671717/1250000000) (imul_py (-2475665583/2500000000) (-9902451707/10000000000) pt102.1 hd15.1 (by norm_num)) (imul_px (-9077971/10000000000) (9077971/10000000000) pt102.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (82952817/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (45514017/312500000) := sin_encl2 _ (1537/512) (iadd (82952817/625000000) (45514017/312500000) (imul_nn (278366401/2000000000) (1391861611/10000000000) pt102.2 hd15.1 (by norm_num)) (imul_nx (-64586933/10000000000) (64586933/10000000000) pt102.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2401817057/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-234717609/1000000000) := imul_px (-2401817057/10000000000) (-234717609/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (157442647/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (352927221/10000000000) := imul_nn (157442647/5000000000) (352927221/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-7118647137/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-6362244179/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35363221981/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (36110349339/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (1491150979/5000000000) (3392480277/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (9780141079/2500000000) (40116341219/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-7205451171/2000000000) (-704152827/200000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6075610419/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (4150590073/5000000000) := iadd (6075610419/10000000000) (4150590073/5000000000) (iadd (21051433137/5000000000) (5438602687/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3954186027/5000000000) (-7038232623/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-17208838357/10000000000) (-16576510303/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (472327941/1000000000) (1058781663/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1687114967/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1361831581/2500000000) := isub (1687114967/5000000000) (1361831581/2500000000) (isub (8668138249/10000000000) (5085302867/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6075610419/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1687114967/5000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (67/128) (17/32) (711/640) (2032731/8388608) (6075610419/10000000000) (1687114967/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (711/640) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (711/640) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp75 rp76 h1 h2
  have hx2 : (100883/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100883/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (395/512) (237/131072) (by norm_num) hx2
  have hc2 : (7156147273/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3590686037/5000000000) := cos_encl2 _ (395/512) (isub (7156147273/10000000000) (3590686037/5000000000) (imul_nn (7168753813/10000000000) (3584382767/5000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-630327/500000000) (630327/500000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6959027479/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3492481761/5000000000) := sin_encl2 _ (395/512) (iadd (6959027479/10000000000) (3492481761/5000000000) (imul_nn (6971989801/10000000000) (17430003/25000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-6481161/5000000000) (6481161/5000000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2475865197/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1249042271/2500000000) := imul_nn (2475865197/5000000000) (1249042271/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (601916551/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4859525233/10000000000) := imul_nn (601916551/1250000000) (4859525233/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7475865197/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3749042271/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (601916551/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4859525233/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp77 rp78 h1 h2
  have hx3 : (39993/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (40167/32768) := imul_nn (39993/32768) (40167/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2505/2048) (87/32768) (by norm_num) hx3
  have hc3 : (338193631/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3431872181/10000000000) := cos_encl2 _ (2505/2048) (isub (338193631/1000000000) (3431872181/10000000000) (imul_nn (3406898241/10000000000) (13627641/40000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-24961931/10000000000) (24961931/10000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4696337289/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9410798611/10000000000) := sin_encl2 _ (2505/2048) (iadd (4696337289/5000000000) (9410798611/10000000000) (imul_nn (376068801/400000000) (2350438291/2500000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-9045447/10000000000) (9045447/10000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (943332191/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (965512907/5000000000) := imul_nn (943332191/5000000000) (965512907/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (327490359/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5295213249/10000000000) := imul_nn (327490359/625000000) (5295213249/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2104799347/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8463597449/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1256897269/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5077369241/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4 : (1614897/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1621967/1048576) := imul_nn (1614897/1048576) (1621967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3161/2048) (3535/1048576) (by norm_num) hx4
  have hc4 : (59914389/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (307058689/10000000000) := cos_encl2 _ (3161/2048) (isub (59914389/2500000000) (307058689/10000000000) (imul_nn (54671469/2000000000) (2733589/100000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-33699789/10000000000) (33699789/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4997642341/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997184607/10000000000) := sin_encl2 _ (3161/2048) (iadd (4997642341/5000000000) (9997184607/10000000000) (imul_nn (9996206241/10000000000) (1249532881/1250000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-921559/10000000000) (921559/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (57374197/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (148621191/10000000000) := imul_nn (57374197/5000000000) (148621191/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4785757187/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2419396573/5000000000) := imul_nn (4785757187/10000000000) (2419396573/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1695314317/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17075816089/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14840935339/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3748382907/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5 : (937419/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (941621/524288) := imul_nn (937419/524288) (941621/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1835/1024) (2101/524288) (by norm_num) hx5
  have hc5 : (-6978319/31250000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1077425193/5000000000) := cos_encl2 _ (1835/1024) (isub (-6978319/31250000) (-1077425193/5000000000) (imul_py (-1096982521/5000000000) (-68560857/312500000) pt61.1 hd5.1 (by norm_num)) (imul_px (-19548519/5000000000) (19548519/5000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2436871873/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9765149757/10000000000) := sin_encl2 _ (1835/1024) (iadd (2436871873/2500000000) (9765149757/10000000000) (imul_nn (1951255891/2000000000) (4878178897/5000000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-8791963/10000000000) (8791963/10000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-961687209/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-916408553/10000000000) := imul_px (-961687209/10000000000) (-916408553/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1036345837/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (841088987/2000000000) := imul_nn (1036345837/2500000000) (841088987/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (15991455961/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1009962971/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18986318687/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19198976563/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp83 rp84 h1 h2
  have hx6 : (65219/32768) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (65501/32768) := imul_nn (65219/32768) (65501/32768) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4085/2048) (141/32768) (by norm_num) hx6
  have hc6 : (-1037947961/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-814661759/2000000000) := cos_encl2 _ (4085/2048) (isub (-1037947961/2500000000) (-814661759/2000000000) (imul_py (-4112569357/10000000000) (-2056265641/5000000000) pt62.1 hd6.1 (by norm_num)) (imul_px (-39222487/10000000000) (39222487/10000000000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (142147093/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1141611367/1250000000) := sin_encl2 _ (4085/2048) (iadd (142147093/156250000) (1141611367/1250000000) (imul_nn (36460441/40000000) (4557597319/5000000000) pt62.2 hd6.1 (by norm_num)) (imul_nx (-8848149/5000000000) (8848149/5000000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-3174331/19531250) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1572368483/10000000000) := imul_px (-3174331/19531250) (-1572368483/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1755880501/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3575154967/10000000000) := imul_nn (1755880501/5000000000) (3575154967/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14366198489/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14587039053/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22498079689/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2277413153/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7 : (2266795/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2276693/1048576) := imul_nn (2266795/1048576) (2276693/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4437/2048) (4949/1048576) (by norm_num) hx7
  have hc7 : (-565001363/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785907887/5000000000) := cos_encl2 _ (4437/2048) (isub (-565001363/1000000000) (-2785907887/5000000000) (imul_py (-112218919/200000000) (-2805441727/5000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-244173/62500000) (244173/62500000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8250942501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1660799809/2000000000) := sin_encl2 _ (4437/2048) (iadd (8250942501/10000000000) (1660799809/2000000000) (imul_nn (331096987/400000000) (8277516871/10000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-13241087/5000000000) (13241087/5000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1020149077/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-990850671/5000000000) := imul_px (-1020149077/5000000000) (-990850671/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2934573663/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (599737807/2000000000) := imul_nn (2934573663/10000000000) (599737807/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2465180067/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12605337711/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3179081669/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5154564113/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp87 rp88 h1 h2
  have hx8 : (302777/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (302777/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4741/2048) (647/131072) (by norm_num) hx8
  have hc8 : (-851218169/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6737034547/10000000000) := cos_encl2 _ (4741/2048) (isub (-851218169/1250000000) (-6737034547/10000000000) (imul_py (-6773431211/10000000000) (-423334293/625000000) pt64.1 hd8.1 (by norm_num)) (imul_px (-36314141/10000000000) (36314141/10000000000) pt64.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3661573847/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7390107593/10000000000) := sin_encl2 _ (4741/2048) (iadd (3661573847/5000000000) (7390107593/10000000000) (imul_nn (7356582829/10000000000) (3678336229/5000000000) pt64.2 hd8.1 (by norm_num)) (imul_nx (-6687027/2000000000) (6687027/2000000000) pt64.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-229308373/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-558010079/2500000000) := imul_px (-229308373/1000000000) (-558010079/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2426224889/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2488512361/10000000000) := imul_nn (2426224889/10000000000) (2488512361/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2006563321/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2074659479/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27858878241/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14130666463/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9 : (39993/16384) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (40167/16384) := imul_nn (39993/16384) (40167/16384) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2505/1024) (87/16384) (by norm_num) hx9
  have hc9 : (-3856304867/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7644467031/10000000000) := cos_encl2 _ (2505/1024) (isub (-3856304867/5000000000) (-7644467031/10000000000) (imul_py (-7678592511/10000000000) (-3839242127/5000000000) pt65.1 hd9.1 (by norm_num)) (imul_px (-34017223/10000000000) (34017223/10000000000) pt65.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1591330437/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (322347981/500000000) := sin_encl2 _ (2505/1024) (iadd (1591330437/2500000000) (322347981/500000000) (imul_nn (256243821/400000000) (6406185843/10000000000) pt65.2 hd9.1 (by norm_num)) (imul_nx (-40773777/10000000000) (40773777/10000000000) pt65.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1220914491/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2379061289/10000000000) := imul_px (-1220914491/5000000000) (-2379061289/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1980974017/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2041121409/10000000000) := imul_nn (1980974017/10000000000) (2041121409/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7590987623/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3997118053/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14919926129/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6060490867/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp91 rp92 h1 h2
  have hx10 : (1341143/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1346857/524288) := imul_nn (1341143/524288) (1346857/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2625/1024) (2857/524288) (by norm_num) hx10
  have hc10 : (-52529459/62500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1043129257/1250000000) := cos_encl2 _ (2625/1024) (isub (-52529459/62500000) (-1043129257/1250000000) (imul_py (-4187467961/5000000000) (-4187405787/5000000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-14888759/5000000000) (14888759/5000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2709376413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1102021791/2000000000) := sin_encl2 _ (2625/1024) (iadd (2709376413/5000000000) (1102021791/2000000000) (imul_nn (5464390323/10000000000) (2732235729/5000000000) pt66.2 hd10.1 (by norm_num)) (imul_nx (-45637497/10000000000) (45637497/10000000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2518173423/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-153482149/625000000) := imul_px (-2518173423/10000000000) (-153482149/625000000) hp10 hc10 (by norm_num)
  have hi10 : (199323771/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1650908151/10000000000) := imul_nn (199323771/1250000000) (1650908151/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (25364071/50000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2769260861/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15717221213/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15976681243/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp93 rp94 h1 h2
  have hx11 : (2793107/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2805101/1048576) := imul_nn (2793107/1048576) (2805101/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5467/2048) (5997/1048576) (by norm_num) hx11
  have hc11 : (-8931895459/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1109965867/1250000000) := cos_encl2 _ (5467/2048) (isub (-8931895459/10000000000) (-1109965867/1250000000) (imul_py (-1113235503/1250000000) (-8905738371/10000000000) pt67.1 hd11.1 (by norm_num)) (imul_px (-5202287/2000000000) (5202287/2000000000) pt67.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2248546497/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2299518087/5000000000) := sin_encl2 _ (5467/2048) (iadd (2248546497/5000000000) (2299518087/5000000000) (imul_nn (4441433/9765625) (284256361/625000000) pt67.2 hd11.1 (by norm_num)) (imul_nx (-25467199/5000000000) (25467199/5000000000) pt67.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2545891237/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2484045297/10000000000) := imul_px (-2545891237/10000000000) (-2484045297/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (157254029/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1310880311/10000000000) := imul_nn (157254029/1250000000) (1310880311/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2526922963/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (122179057/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16346237329/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33264242797/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp95 rp96 h1 h2
  have hx12 : (2894673/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2907311/1048576) := imul_nn (2894673/1048576) (2907311/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2833/1024) (6319/1048576) (by norm_num) hx12
  have hc12 : (-1865436183/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4641433911/5000000000) := cos_encl2 _ (2833/1024) (isub (-1865436183/2000000000) (-4641433911/5000000000) (imul_py (-186102177/200000000) (-9304939887/10000000000) pt68.1 hd12.1 (by norm_num)) (imul_px (-4414413/2000000000) (4414413/2000000000) pt68.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (721300161/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3718717473/10000000000) := sin_encl2 _ (2833/1024) (iadd (721300161/2000000000) (3718717473/10000000000) (imul_nn (732515177/2000000000) (3662642393/10000000000) pt68.2 hd12.1 (by norm_num)) (imul_nx (-1401877/250000000) (1401877/250000000) pt68.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2540192801/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2479515747/10000000000) := imul_px (-2540192801/10000000000) (-2479515747/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (240830089/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (50638341/500000000) := imul_nn (240830089/2500000000) (50638341/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-6634919/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (287480339/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16827897507/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34277009617/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp97 rp98 h1 h2
  have hx13 : (2987829/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3000523/1048576) := imul_nn (2987829/1048576) (3000523/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (731/256) (6347/1048576) (by norm_num) hx13
  have hc13 : (-4805267091/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1197023891/1250000000) := cos_encl2 _ (731/256) (isub (-4805267091/5000000000) (-1197023891/1250000000) (imul_py (-299795329/312500000) (-4796637391/5000000000) pt69.1 hd13.1 (by norm_num)) (imul_px (-8541827/5000000000) (8541827/5000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (110569513/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (720106821/2500000000) := sin_encl2 _ (731/256) (iadd (110569513/400000000) (720106821/2500000000) (imul_nn (1411153351/5000000000) (2822358407/10000000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-58068877/10000000000) (58068877/10000000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1254983729/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1225688737/5000000000) := imul_px (-1254983729/5000000000) (-1225688737/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (176902023/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (94034559/1250000000) := imul_nn (176902023/2500000000) (94034559/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-157702331/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-469104199/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17181701553/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35029286089/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp100 rp101 h1 h2
  have hx14 : (192137/65536) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (192951/65536) := imul_nn (192137/65536) (192951/65536) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6017/2048) (407/65536) (by norm_num) hx14
  have hc14 : (-4902999333/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9780695173/10000000000) := cos_encl2 _ (6017/2048) (isub (-4902999333/5000000000) (-9780695173/10000000000) (imul_py (-9793441349/10000000000) (-979325249/1000000000) pt70.1 hd14.1 (by norm_num)) (imul_px (-12557317/10000000000) (12557317/10000000000) pt70.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1961146107/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2082826051/10000000000) := sin_encl2 _ (6017/2048) (iadd (1961146107/10000000000) (2082826051/10000000000) (imul_nn (1010983291/5000000000) (252750697/1250000000) pt70.2 hd14.1 (by norm_num)) (imul_nx (-2432819/400000000) (2432819/400000000) pt70.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2463574503/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2407071139/10000000000) := imul_px (-2463574503/10000000000) (-2407071139/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (482646489/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (32704453/625000000) := imul_nn (482646489/10000000000) (32704453/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-4986811799/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-856697587/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6969209919/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35552557337/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp103 rp104 h1 h2
  have hx15 : (3154251/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3167925/1048576) := imul_nn (3154251/1048576) (3167925/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3087/1024) (6837/1048576) (by norm_num) hx15
  have hc15 : (-9927788871/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-495553411/500000000) := cos_encl2 _ (3087/1024) (isub (-9927788871/10000000000) (-495553411/500000000) (imul_py (-1239941747/1250000000) (-1983864623/2000000000) pt105.1 hd15.1 (by norm_num)) (imul_px (-1650979/2000000000) (1650979/2000000000) pt105.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (600665233/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (665356743/5000000000) := sin_encl2 _ (3087/1024) (iadd (600665233/5000000000) (665356743/5000000000) (imul_nn (1266008519/10000000000) (1266035433/10000000000) pt105.2 hd15.1 (by norm_num)) (imul_nx (-64678053/10000000000) (64678053/10000000000) pt105.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2405705953/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1175687029/5000000000) := imul_px (-2405705953/10000000000) (-1175687029/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (57002479/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (322459049/10000000000) := imul_nn (57002479/2000000000) (322459049/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-924064719/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-6634861993/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3513106199/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17937508193/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16 : (3229795/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3243933/1048576) := imul_nn (3229795/1048576) (3243933/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3161/1024) (7069/1048576) (by norm_num) hx16
  have hc16 : (-9988739317/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4990571873/5000000000) := cos_encl2 _ (3161/1024) (isub (-9988739317/10000000000) (-4990571873/5000000000) (imul_py (-9985054983/10000000000) (-124810351/125000000) pt106.1 hd16.1 (by norm_num)) (imul_px (-1842167/5000000000) (1842167/5000000000) pt106.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (239593293/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (613827979/10000000000) := sin_encl2 _ (3161/1024) (iadd (239593293/5000000000) (613827979/10000000000) (imul_nn (34156317/625000000) (546513493/10000000000) pt106.2 hd16.1 (by norm_num)) (imul_nx (-33657243/5000000000) (33657243/5000000000) pt106.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2340073039/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-228818567/1000000000) := imul_px (-2340073039/10000000000) (-228818567/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (109853931/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (71901081/5000000000) := imul_nn (109853931/10000000000) (71901081/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-9732590791/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-8923047663/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35240915921/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (9004704637/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (65354353/156250000) (4638187799/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (3915045503/1000000000) (40183494443/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2340073039/625000000) (-228818567/62500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (2945982499/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (4105355761/5000000000) := iadd (2945982499/5000000000) (4105355761/5000000000) (iadd (21666566811/5000000000) (22410841121/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5428960801/5000000000) (-9912948263/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-3433043643/2000000000) (-16519179337/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (109853931/625000000) (71901081/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3360423143/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (343412941/625000000) := isub (3360423143/10000000000) (343412941/625000000) (isub (1132251547/2000000000) (56658359/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2945982499/5000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3360423143/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (67/128) (17/32) (357/320) (3930417/16777216) (2945982499/5000000000) (3360423143/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (177/160) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (711/640) with g2 | g2
    · 
      rcases le_total σ (133/256) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (133/256) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (711/640) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (177/160) ≤ |s.im| → |s.im| ≤ (357/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c52
end EM

#print axioms EM.RB_T120_c52.zeta_ne_zero_rect
