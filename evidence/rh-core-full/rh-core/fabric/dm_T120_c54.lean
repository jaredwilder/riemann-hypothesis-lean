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

namespace RB_T120_c54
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

theorem pt0 : ((7270121693/10000000000) ≤ Real.cos (775/1024) ∧ Real.cos (775/1024) ≤ (3635060847/5000000000)) ∧ ((343312287/500000000) ≤ Real.sin (775/1024) ∧ Real.sin (775/1024) ≤ (6866245741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((906576993/2500000000) ≤ Real.cos (2457/2048) ∧ Real.cos (2457/2048) ≤ (3626307973/10000000000)) ∧ ((291229027/312500000) ≤ Real.sin (2457/2048) ∧ Real.sin (2457/2048) ≤ (1863865773/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((566058971/10000000000) ≤ Real.cos (3101/2048) ∧ Real.cos (3101/2048) ≤ (141514743/2500000000)) ∧ ((9983966007/10000000000) ≤ Real.sin (3101/2048) ∧ Real.sin (3101/2048) ≤ (1247995751/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1859279281/10000000000) ≤ Real.cos (225/128) ∧ Real.cos (225/128) ≤ (-23240991/125000000)) ∧ ((196512677/200000000) ≤ Real.sin (225/128) ∧ Real.sin (225/128) ≤ (9825633851/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-3013627/8000000) ≤ Real.cos (501/256) ∧ Real.cos (501/256) ≤ (-3767033749/10000000000)) ∧ ((9263339393/10000000000) ≤ Real.sin (501/256) ∧ Real.sin (501/256) ≤ (4631669697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-329175917/625000000) ≤ Real.cos (4353/2048) ∧ Real.cos (4353/2048) ≤ (-5266814671/10000000000)) ∧ ((1062578403/1250000000) ≤ Real.sin (4353/2048) ∧ Real.sin (4353/2048) ≤ (340025089/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3221852323/5000000000) ≤ Real.cos (4651/2048) ∧ Real.cos (4651/2048) ≤ (-1288740929/2000000000)) ∧ ((3823567393/5000000000) ≤ Real.sin (4651/2048) ∧ Real.sin (4651/2048) ≤ (7647134787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7373277489/10000000000) ≤ Real.cos (4915/2048) ∧ Real.cos (4915/2048) ≤ (-460829843/625000000)) ∧ ((1688837971/2500000000) ≤ Real.sin (4915/2048) ∧ Real.sin (4915/2048) ≤ (1351070377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-25307001/31250000) ≤ Real.cos (2575/1024) ∧ Real.cos (2575/1024) ≤ (-8098240319/10000000000)) ∧ ((733341067/1250000000) ≤ Real.sin (2575/1024) ∧ Real.sin (2575/1024) ≤ (5866728537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2274778961/2500000000) ≤ Real.cos (2779/1024) ∧ Real.cos (2779/1024) ≤ (-9099115843/10000000000)) ∧ ((1037005631/2500000000) ≤ Real.sin (2779/1024) ∧ Real.sin (2779/1024) ≤ (165920901/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-589154287/625000000) ≤ Real.cos (5737/2048) ∧ Real.cos (5737/2048) ≤ (-9426468591/10000000000)) ∧ ((1668958499/5000000000) ≤ Real.sin (5737/2048) ∧ Real.sin (5737/2048) ≤ (3337916999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9665777907/10000000000) ≤ Real.cos (5903/2048) ∧ Real.cos (5903/2048) ≤ (-4832888953/5000000000)) ∧ ((2563735059/10000000000) ≤ Real.sin (5903/2048) ∧ Real.sin (5903/2048) ≤ (128186753/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-2457765811/2500000000) ≤ Real.cos (6057/2048) ∧ Real.cos (6057/2048) ≤ (-9831063243/10000000000)) ∧ ((1830353929/10000000000) ≤ Real.sin (6057/2048) ∧ Real.sin (6057/2048) ≤ (183035393/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 69 128 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 68 128 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((3611507483/5000000000) ≤ Real.cos (391/512) ∧ Real.cos (391/512) ≤ (7223014967/10000000000)) ∧ ((6915783021/10000000000) ≤ Real.sin (391/512) ∧ Real.sin (391/512) ≤ (3457891511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((882639871/2500000000) ≤ Real.cos (1239/1024) ∧ Real.cos (1239/1024) ≤ (706111897/2000000000)) ∧ ((935602211/1000000000) ≤ Real.sin (1239/1024) ∧ Real.sin (1239/1024) ≤ (9356022111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((54908399/1250000000) ≤ Real.cos (3127/2048) ∧ Real.cos (3127/2048) ≤ (439267193/10000000000)) ∧ ((4995173779/5000000000) ≤ Real.sin (3127/2048) ∧ Real.sin (3127/2048) ≤ (9990347559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-2007788463/10000000000) ≤ Real.cos (3631/2048) ∧ Real.cos (3631/2048) ≤ (-1003894231/5000000000)) ∧ ((2449091483/2500000000) ≤ Real.sin (3631/2048) ∧ Real.sin (3631/2048) ≤ (9796365933/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-1960146743/5000000000) ≤ Real.cos (2021/1024) ∧ Real.cos (2021/1024) ≤ (-784058697/2000000000)) ∧ ((4599763553/5000000000) ≤ Real.sin (2021/1024) ∧ Real.sin (2021/1024) ≤ (9199527107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-1083904519/2000000000) ≤ Real.cos (2195/1024) ∧ Real.cos (2195/1024) ≤ (-2709761297/5000000000)) ∧ ((8404092743/10000000000) ≤ Real.sin (2195/1024) ∧ Real.sin (2195/1024) ≤ (1050511593/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-1647956063/2500000000) ≤ Real.cos (4691/2048) ∧ Real.cos (4691/2048) ≤ (-6591824251/10000000000)) ∧ ((1879957663/2500000000) ≤ Real.sin (4691/2048) ∧ Real.sin (4691/2048) ≤ (7519830653/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-7510254831/10000000000) ≤ Real.cos (4957/2048) ∧ Real.cos (4957/2048) ≤ (-751025483/1000000000)) ∧ ((660273219/1000000000) ≤ Real.sin (4957/2048) ∧ Real.sin (4957/2048) ≤ (6602732191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-822518273/1000000000) ≤ Real.cos (5195/2048) ∧ Real.cos (5195/2048) ≤ (-8225182729/10000000000)) ∧ ((5687386839/10000000000) ≤ Real.sin (5195/2048) ∧ Real.sin (5195/2048) ≤ (142184671/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-8775868331/10000000000) ≤ Real.cos (2705/1024) ∧ Real.cos (2705/1024) ≤ (-877586833/1000000000)) ∧ ((2397088601/5000000000) ≤ Real.sin (2705/1024) ∧ Real.sin (2705/1024) ≤ (4794177203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-9193827189/10000000000) ≤ Real.cos (2803/1024) ∧ Real.cos (2803/1024) ≤ (-2298456797/2500000000)) ∧ ((983410571/2500000000) ≤ Real.sin (2803/1024) ∧ Real.sin (2803/1024) ≤ (786728457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-2376285861/2500000000) ≤ Real.cos (5787/2048) ∧ Real.cos (5787/2048) ≤ (-9505143443/10000000000)) ∧ ((1553403369/5000000000) ≤ Real.sin (5787/2048) ∧ Real.sin (5787/2048) ≤ (3106806739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-75989199/78125000) ≤ Real.cos (2977/1024) ∧ Real.cos (2977/1024) ≤ (-9726617471/10000000000)) ∧ ((580566133/2500000000) ≤ Real.sin (2977/1024) ∧ Real.sin (2977/1024) ≤ (2322264533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-9874363287/10000000000) ≤ Real.cos (6109/2048) ∧ Real.cos (6109/2048) ≤ (-4937181643/5000000000)) ∧ ((1580173941/10000000000) ≤ Real.sin (6109/2048) ∧ Real.sin (6109/2048) ≤ (790086971/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-4980918119/5000000000) ≤ Real.cos (6255/2048) ∧ Real.cos (6255/2048) ≤ (-9961836237/10000000000)) ∧ ((872822311/10000000000) ≤ Real.sin (6255/2048) ∧ Real.sin (6255/2048) ≤ (109102789/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 69 128 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 68 128 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((-9997899049/10000000000) ≤ Real.cos (799/256) ∧ Real.cos (799/256) ≤ (-1249737381/1250000000)) ∧ ((204974679/10000000000) ≤ Real.sin (799/256) ∧ Real.sin (799/256) ≤ (5124367/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 69 128 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 68 128 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (87/80) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (197493/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199307/262144) := imul_nn (197493/262144) (199307/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (775/1024) (907/262144) (by norm_num) hx2
  have hc2 : (1811580361/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7293878427/10000000000) := cos_encl2 _ (775/1024) (isub (1811580361/2500000000) (7293878427/10000000000) (imul_nn (7270078177/10000000000) (3635060847/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-23756733/10000000000) (23756733/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (273642021/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6891399857/10000000000) := sin_encl2 _ (775/1024) (iadd (273642021/400000000) (6891399857/10000000000) (imul_nn (6866204641/10000000000) (6866245741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6288529/2500000000) (6288529/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2493523769/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5047036301/10000000000) := imul_nn (2493523769/5000000000) (5047036301/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (470813287/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2384269603/5000000000) := imul_nn (470813287/1000000000) (2384269603/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7493523769/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15047036301/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (470813287/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2384269603/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1252391/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1263577/1048576) := imul_nn (1252391/1048576) (1263577/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2457/2048) (5593/1048576) (by norm_num) hx3
  have hc3 : (3576548013/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1838008173/5000000000) := cos_encl2 _ (2457/2048) (isub (3576548013/10000000000) (1838008173/5000000000) (imul_nn (1813128193/5000000000) (3626307973/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49708373/10000000000) (49708373/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1162481741/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9338671231/10000000000) := sin_encl2 _ (2457/2048) (iadd (1162481741/1250000000) (9338671231/10000000000) (imul_nn (4659598147/5000000000) (1863865773/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9671183/5000000000) (9671183/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (494544929/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (25634031/125000000) := imul_nn (494544929/2500000000) (25634031/125000000) hp3 hc3 (by norm_num)
  have hi3 : (642965729/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (651215243/1250000000) := imul_nn (642965729/1250000000) (651215243/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8482613627/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17097758781/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4925929351/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (199565223/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (395207/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (398649/262144) := imul_nn (395207/262144) (398649/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3101/2048) (1721/262144) (by norm_num) hx4
  have hc4 : (62562637/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (78950581/1250000000) := cos_encl2 _ (3101/2048) (isub (62562637/1250000000) (78950581/1250000000) (imul_nn (141511693/2500000000) (141514743/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16386419/2500000000) (16386419/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9980034619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9987682239/10000000000) := sin_encl2 _ (3101/2048) (iadd (9980034619/10000000000) (9987682239/10000000000) (imul_nn (199675017/200000000) (1247995751/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3716231/10000000000) (3716231/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (11852963/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (60482687/2000000000) := imul_nn (11852963/500000000) (60482687/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4726981913/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (597765013/1250000000) := imul_nn (4726981913/10000000000) (597765013/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (8601143257/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2175021527/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2915768123/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7380190627/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (458821/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (462779/262144) := imul_nn (458821/262144) (462779/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (225/128) (1979/262144) (by norm_num) hx5
  have hc5 : (-9667279/50000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1785049779/10000000000) := cos_encl2 _ (225/128) (isub (-9667279/50000000) (-1785049779/10000000000) (imul_py (-1859279281/10000000000) (-929613149/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74176519/10000000000) (74176519/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9811317629/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4919835041/5000000000) := sin_encl2 _ (225/128) (iadd (9811317629/10000000000) (4919835041/5000000000) (imul_nn (491267693/500000000) (9825633851/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-14036231/10000000000) (14036231/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-822255079/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-187413849/2500000000) := imul_px (-822255079/10000000000) (-187413849/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4120393331/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4184589427/10000000000) := imul_nn (4120393331/10000000000) (4184589427/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3276006287/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (832525841/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9349616973/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18944970681/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1021595/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1030501/524288) := imul_nn (1021595/524288) (1030501/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (501/256) (4453/524288) (by norm_num) hx6
  have hc6 : (-769142243/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-368822041/1000000000) := cos_encl2 _ (501/256) (isub (-769142243/2000000000) (-368822041/1000000000) (imul_py (-3013627/8000000) (-30135183/80000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-15735493/2000000000) (15735493/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9231010259/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9295334407/10000000000) := sin_encl2 _ (501/256) (iadd (9231010259/10000000000) (9295334407/10000000000) (imul_nn (1157875659/1250000000) (4631669697/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-31995013/10000000000) (31995013/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1484512981/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-56157079/400000000) := imul_px (-1484512981/10000000000) (-56157079/400000000) hp6 hc6 (by norm_num)
  have hi6 : (1756899381/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3588164533/10000000000) := imul_nn (1756899381/5000000000) (3588164533/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7447759227/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3049317969/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5553258177/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11266567607/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (554743/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (559625/262144) := imul_nn (554743/262144) (559625/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4353/2048) (2441/262144) (by norm_num) hx7
  have hc7 : (-5345969759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-324214453/625000000) := cos_encl2 _ (4353/2048) (isub (-5345969759/10000000000) (-324214453/625000000) (imul_py (-329175917/625000000) (-1053317267/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-79155087/10000000000) (79155087/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4225607909/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8549670097/10000000000) := sin_encl2 _ (4353/2048) (iadd (4225607909/5000000000) (8549670097/10000000000) (imul_nn (850025869/1000000000) (340025089/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6130359/1250000000) (6130359/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1901377353/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-181715291/1000000000) := imul_px (-1901377353/10000000000) (-181715291/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2960453967/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1520411621/5000000000) := imul_nn (2960453967/10000000000) (1520411621/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (12994141101/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2685887387/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1006939467/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3196744807/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (592735/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (597921/262144) := imul_nn (592735/262144) (597921/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4651/2048) (2593/262144) (by norm_num) hx8
  have hc8 : (-6519346357/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6367747701/10000000000) := cos_encl2 _ (4651/2048) (isub (-6519346357/10000000000) (-6367747701/10000000000) (imul_py (-3221852323/5000000000) (-1610847353/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-75641711/10000000000) (75641711/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (758302271/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7710872757/10000000000) := sin_encl2 _ (4651/2048) (iadd (758302271/1000000000) (7710872757/10000000000) (imul_nn (191169017/250000000) (7647134787/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-6373797/1000000000) (6373797/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2159920199/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1037847909/5000000000) := imul_px (-2159920199/10000000000) (-1037847909/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2471839223/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2554683999/10000000000) := imul_nn (2471839223/10000000000) (2554683999/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5417110451/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11353741117/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13822662949/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5625728491/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2505553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2527407/1048576) := imul_nn (2505553/1048576) (2527407/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4915/2048) (10927/1048576) (by norm_num) hx9
  have hc9 : (-1488734731/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3651240489/5000000000) := cos_encl2 _ (4915/2048) (isub (-1488734731/2000000000) (-3651240489/5000000000) (imul_py (-7373277489/10000000000) (-921609643/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-35198083/5000000000) (35198083/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3339074823/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (683218733/1000000000) := sin_encl2 _ (4915/2048) (iadd (3339074823/5000000000) (683218733/1000000000) (imul_nn (6754985091/10000000000) (1351070377/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-15367089/2000000000) (15367089/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-23165739/100000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1116976191/5000000000) := imul_px (-23165739/100000000) (-1116976191/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2042958873/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2126270923/10000000000) := imul_nn (2042958873/10000000000) (2126270923/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4258823501/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1823957747/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29688284771/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15127456689/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1312633/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1324167/524288) := imul_nn (1312633/524288) (1324167/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2575/1024) (5767/524288) (by norm_num) hx10
  have hc10 : (-1632554491/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8033218269/10000000000) := cos_encl2 _ (2575/1024) (isub (-1632554491/2000000000) (-8033218269/10000000000) (imul_py (-25307001/31250000) (-2024437601/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-12906427/2000000000) (12906427/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (577729557/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2977903293/5000000000) := sin_encl2 _ (2575/1024) (iadd (577729557/1000000000) (2977903293/5000000000) (imul_nn (5866373619/10000000000) (5866728537/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-89078049/10000000000) (89078049/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2402082233/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-464362207/2000000000) := imul_px (-2402082233/10000000000) (-464362207/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1669790133/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1752632119/10000000000) := imul_nn (1669790133/10000000000) (1752632119/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6115564769/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (67979777/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3919759363/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32007545497/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2734383/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2758353/1048576) := imul_nn (2734383/1048576) (2758353/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1341/512) (11985/1048576) (by norm_num) hx11
  have hc11 : (-1090377183/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2152095157/2500000000) := cos_encl2 _ (1341/512) (isub (-1090377183/1250000000) (-2152095157/2500000000) (imul_py (-4332991039/5000000000) (-4332708007/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-28517693/5000000000) (28517693/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (978137863/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2544557961/5000000000) := sin_encl2 _ (1341/512) (iadd (978137863/2000000000) (2544557961/5000000000) (imul_nn (2494869821/5000000000) (998013119/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-99050327/10000000000) (99050327/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-610052363/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2363444933/10000000000) := imul_px (-610052363/2500000000) (-2363444933/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1342746723/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (355912069/2500000000) := imul_nn (1342746723/10000000000) (355912069/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (3675355317/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4434532767/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32700821627/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33431193773/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2833359/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2858033/1048576) := imul_nn (2833359/1048576) (2858033/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2779/1024) (12337/1048576) (by norm_num) hx12
  have hc12 : (-9147919321/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4524841293/5000000000) := cos_encl2 _ (2779/1024) (isub (-9147919321/10000000000) (-4524841293/5000000000) (imul_py (-2274778961/2500000000) (-9098486063/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-48803477/10000000000) (48803477/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4040679959/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4255077991/10000000000) := sin_encl2 _ (2779/1024) (iadd (4040679959/10000000000) (4255077991/10000000000) (imul_nn (165909417/400000000) (165920901/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-53527733/5000000000) (53527733/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-38179263/156250000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-94830261/400000000) := imul_px (-38179263/156250000) (-94830261/400000000) hp12 hc12 (by norm_num)
  have hi12 : (6615887/62500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (568280453/5000000000) := imul_nn (6615887/62500000) (568280453/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (246376497/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1031888121/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33759363547/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34567754679/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1462297/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1475047/524288) := imul_nn (1462297/524288) (1475047/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5737/2048) (6375/524288) (by norm_num) hx13
  have hc13 : (-1893411097/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9385184847/10000000000) := cos_encl2 _ (5737/2048) (isub (-1893411097/2000000000) (-9385184847/10000000000) (imul_py (-589154287/625000000) (-471288587/500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-40586893/10000000000) (40586893/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1611525267/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3452536707/10000000000) := sin_encl2 _ (5737/2048) (iadd (1611525267/5000000000) (3452536707/10000000000) (imul_nn (1668835121/5000000000) (3337916999/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-28654927/2500000000) (28654927/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-151465189/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-58870467/250000000) := imul_px (-151465189/625000000) (-58870467/250000000) hp13 hc13 (by norm_num)
  have hi13 : (80868941/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (35352179/400000000) := imul_nn (80868941/1000000000) (35352179/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-1191560539/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-145521219/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34568052957/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17725779577/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1504671/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1517665/524288) := imul_nn (1504671/524288) (1517665/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5903/2048) (6497/524288) (by norm_num) hx14
  have hc14 : (-387901913/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2408316459/2500000000) := cos_encl2 _ (5903/2048) (isub (-387901913/400000000) (-2408316459/2500000000) (imul_py (-9665777907/10000000000) (-4832517877/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-15884959/5000000000) (15884959/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (488751893/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1341756903/5000000000) := sin_encl2 _ (5903/2048) (iadd (488751893/2000000000) (1341756903/5000000000) (imul_nn (2563538211/10000000000) (128186753/500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-59889373/5000000000) (59889373/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-238661111/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1161204419/5000000000) := imul_px (-238661111/1000000000) (-1161204419/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (589146887/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (660425087/10000000000) := imul_nn (589146887/10000000000) (660425087/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3578171649/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-653362819/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8789299961/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36111984241/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3087685/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3114683/1048576) := imul_nn (3087685/1048576) (3114683/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6057/2048) (13499/1048576) (by norm_num) hx15
  have hc15 : (-492731329/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9806685251/10000000000) := cos_encl2 _ (6057/2048) (isub (-492731329/500000000) (-9806685251/10000000000) (imul_py (-2457765811/2500000000) (-9830248587/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2945417/1250000000) (2945417/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1703640591/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (978457797/5000000000) := sin_encl2 _ (6057/2048) (iadd (1703640591/10000000000) (978457797/5000000000) (imul_nn (366040451/2000000000) (183035393/1000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-988763/78125000) (988763/78125000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-233798637/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-569475859/2500000000) := imul_px (-233798637/1000000000) (-569475859/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (19786139/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (232136751/5000000000) := imul_nn (19786139/500000000) (232136751/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5916158019/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-611419339/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34719651/9765625) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (36576257743/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (563652203/2500000000) (86662471/312500000) hM hS15 (by norm_num)
  have e2 := imul_nn (38663803353/10000000000) (5014947839/1250000000) hT hI15 (by norm_num)
  have e3 := icmul (-701395911/200000000) (-1708427577/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1169723323/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (2181057561/2500000000) := iadd (1169723323/2000000000) (2181057561/2500000000) (iadd (8183682433/2000000000) (5361597723/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1622321457/2500000000) (-5319348249/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-8572560409/5000000000) (-2048459409/1250000000) hM hI15 (by norm_num)
  have f3 := icmul (59358417/100000000) (696410253/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1467143457/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5889930869/10000000000) := isub (1467143457/5000000000) (5889930869/10000000000) (isub (2474597361/2500000000) (11825772569/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1169723323/2000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1467143457/5000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (17/32) (69/128) (351/320) (1990177/8388608) (1169723323/2000000000) (1467143457/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (87/80) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2 : (197493/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199307/262144) := imul_nn (197493/262144) (199307/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (775/1024) (907/262144) (by norm_num) hx2
  have hc2 : (1811580361/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7293878427/10000000000) := cos_encl2 _ (775/1024) (isub (1811580361/2500000000) (7293878427/10000000000) (imul_nn (7270078177/10000000000) (3635060847/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-23756733/10000000000) (23756733/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (273642021/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6891399857/10000000000) := sin_encl2 _ (775/1024) (iadd (273642021/400000000) (6891399857/10000000000) (imul_nn (6866204641/10000000000) (6866245741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6288529/2500000000) (6288529/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (99202293/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (200791171/400000000) := imul_nn (99202293/200000000) (200791171/400000000) hp2 hc2 (by norm_num)
  have hi2 : (117067657/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (592848279/1250000000) := imul_nn (117067657/250000000) (592848279/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (299202293/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (600791171/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (117067657/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (592848279/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (1252391/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1263577/1048576) := imul_nn (1252391/1048576) (1263577/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2457/2048) (5593/1048576) (by norm_num) hx3
  have hc3 : (3576548013/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1838008173/5000000000) := cos_encl2 _ (2457/2048) (isub (3576548013/10000000000) (1838008173/5000000000) (imul_nn (1813128193/5000000000) (3626307973/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49708373/10000000000) (49708373/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1162481741/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9338671231/10000000000) := sin_encl2 _ (2457/2048) (iadd (1162481741/1250000000) (9338671231/10000000000) (imul_nn (4659598147/5000000000) (1863865773/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9671183/5000000000) (9671183/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (245159249/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2033196497/10000000000) := imul_nn (245159249/1250000000) (2033196497/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (509976703/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5165198369/10000000000) := imul_nn (509976703/1000000000) (5165198369/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8460694321/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4263243943/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (978247331/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9907984601/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4 : (395207/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (398649/262144) := imul_nn (395207/262144) (398649/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3101/2048) (1721/262144) (by norm_num) hx4
  have hc4 : (62562637/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (78950581/1250000000) := cos_encl2 _ (3101/2048) (isub (62562637/1250000000) (78950581/1250000000) (imul_nn (141511693/2500000000) (141514743/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16386419/2500000000) (16386419/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9980034619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9987682239/10000000000) := sin_encl2 _ (3101/2048) (iadd (9980034619/10000000000) (9987682239/10000000000) (imul_nn (199675017/200000000) (1247995751/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3716231/10000000000) (3716231/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (46901131/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (299155839/10000000000) := imul_nn (46901131/2000000000) (299155839/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4676062799/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4730607139/10000000000) := imul_nn (4676062799/10000000000) (4730607139/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17155894297/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17352131611/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14458536109/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (731929587/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5 : (458821/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (462779/262144) := imul_nn (458821/262144) (462779/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (225/128) (1979/262144) (by norm_num) hx5
  have hc5 : (-9667279/50000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1785049779/10000000000) := cos_encl2 _ (225/128) (isub (-9667279/50000000) (-1785049779/10000000000) (imul_py (-1859279281/10000000000) (-929613149/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74176519/10000000000) (74176519/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9811317629/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4919835041/5000000000) := sin_encl2 _ (225/128) (iadd (9811317629/10000000000) (4919835041/5000000000) (imul_nn (491267693/500000000) (9825633851/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-14036231/10000000000) (14036231/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-162396211/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-370144197/5000000000) := imul_px (-162396211/2000000000) (-370144197/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4068908699/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2066151627/5000000000) := imul_nn (4068908699/10000000000) (2066151627/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8171956621/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16611843217/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2315930601/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9385447497/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp50 rp51 h1 h2
  have hx6 : (1021595/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1030501/524288) := imul_nn (1021595/524288) (1030501/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (501/256) (4453/524288) (by norm_num) hx6
  have hc6 : (-769142243/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-368822041/1000000000) := cos_encl2 _ (501/256) (isub (-769142243/2000000000) (-368822041/1000000000) (imul_py (-3013627/8000000) (-30135183/80000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-15735493/2000000000) (15735493/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9231010259/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9295334407/10000000000) := sin_encl2 _ (501/256) (iadd (9231010259/10000000000) (9295334407/10000000000) (imul_nn (1157875659/1250000000) (4631669697/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-31995013/10000000000) (31995013/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-11436541/78125000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-346102889/2500000000) := imul_px (-11436541/78125000) (-346102889/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3464954873/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1769143311/5000000000) := imul_nn (3464954873/10000000000) (1769143311/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7440017997/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15227431661/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21992399681/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1394323851/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7 : (554743/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (559625/262144) := imul_nn (554743/262144) (559625/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4353/2048) (2441/262144) (by norm_num) hx7
  have hc7 : (-5345969759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-324214453/625000000) := cos_encl2 _ (4353/2048) (isub (-5345969759/10000000000) (-324214453/625000000) (imul_py (-329175917/625000000) (-1053317267/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-79155087/10000000000) (79155087/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4225607909/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8549670097/10000000000) := sin_encl2 _ (4353/2048) (iadd (4225607909/5000000000) (8549670097/10000000000) (imul_nn (850025869/1000000000) (340025089/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6130359/1250000000) (6130359/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-936345207/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-894868449/5000000000) := imul_px (-936345207/5000000000) (-894868449/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2915788579/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2994944969/10000000000) := imul_nn (2915788579/10000000000) (2994944969/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (650367279/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13437694763/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1245409413/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5060825317/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp54 rp55 h1 h2
  have hx8 : (592735/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (597921/262144) := imul_nn (592735/262144) (597921/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4651/2048) (2593/262144) (by norm_num) hx8
  have hc8 : (-6519346357/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6367747701/10000000000) := cos_encl2 _ (4651/2048) (isub (-6519346357/10000000000) (-6367747701/10000000000) (imul_py (-3221852323/5000000000) (-1610847353/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-75641711/10000000000) (75641711/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (758302271/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7710872757/10000000000) := sin_encl2 _ (4651/2048) (iadd (758302271/1000000000) (7710872757/10000000000) (imul_nn (191169017/250000000) (7647134787/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-6373797/1000000000) (6373797/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1062557201/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2042247071/10000000000) := imul_px (-1062557201/5000000000) (-2042247071/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (152000427/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (314189603/1250000000) := imul_nn (152000427/625000000) (314189603/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (5441115589/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2848861923/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6835048773/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27817643409/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp56 rp57 h1 h2
  have hx9 : (2505553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2527407/1048576) := imul_nn (2505553/1048576) (2527407/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4915/2048) (10927/1048576) (by norm_num) hx9
  have hc9 : (-1488734731/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3651240489/5000000000) := cos_encl2 _ (4915/2048) (isub (-1488734731/2000000000) (-3651240489/5000000000) (imul_py (-7373277489/10000000000) (-921609643/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-35198083/5000000000) (35198083/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3339074823/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (683218733/1000000000) := sin_encl2 _ (4915/2048) (iadd (3339074823/5000000000) (683218733/1000000000) (imul_nn (6754985091/10000000000) (1351070377/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-15367089/2000000000) (15367089/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-569286957/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-219593183/1000000000) := imul_px (-569286957/2500000000) (-219593183/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (1004094459/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1045041821/5000000000) := imul_nn (1004094459/5000000000) (1045041821/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (172101667/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4599757931/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2934838401/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29907727051/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10 : (1312633/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1324167/524288) := imul_nn (1312633/524288) (1324167/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2575/1024) (5767/524288) (by norm_num) hx10
  have hc10 : (-1632554491/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8033218269/10000000000) := cos_encl2 _ (2575/1024) (isub (-1632554491/2000000000) (-8033218269/10000000000) (imul_py (-25307001/31250000) (-2024437601/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-12906427/2000000000) (12906427/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (577729557/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2977903293/5000000000) := sin_encl2 _ (2575/1024) (iadd (577729557/1000000000) (2977903293/5000000000) (imul_nn (5866373619/10000000000) (5866728537/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-89078049/10000000000) (89078049/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-235925803/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1140208647/5000000000) := imul_px (-235925803/1000000000) (-1140208647/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (41000519/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1721386281/10000000000) := imul_nn (41000519/250000000) (1721386281/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (156145633/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (864887321/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3098840477/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7907278333/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp60 rp61 h1 h2
  have hx11 : (2734383/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2758353/1048576) := imul_nn (2734383/1048576) (2758353/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1341/512) (11985/1048576) (by norm_num) hx11
  have hc11 : (-1090377183/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2152095157/2500000000) := cos_encl2 _ (1341/512) (isub (-1090377183/1250000000) (-2152095157/2500000000) (imul_py (-4332991039/5000000000) (-4332708007/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-28517693/5000000000) (28517693/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (978137863/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2544557961/5000000000) := sin_encl2 _ (1341/512) (iadd (978137863/2000000000) (2544557961/5000000000) (imul_nn (2494869821/5000000000) (998013119/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-99050327/10000000000) (99050327/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-149682579/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-463916217/2000000000) := imul_px (-149682579/625000000) (-463916217/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (5147759/39062500) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1397226589/10000000000) := imul_nn (5147759/39062500) (1397226589/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (481363007/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4599517483/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16153115537/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33026339921/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-212009009/1000000000) (-17449409/100000000) hM hS11 (by norm_num)
  have e2 := imul_nn (8783256573/2500000000) (36225766601/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-1646508369/625000000) (-5103078387/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (3334401149/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (4482716883/5000000000) := iadd (3334401149/5000000000) (4482716883/5000000000) (iadd (16506468101/5000000000) (34480825701/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (52348227/125000000) (252254787/500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-7611539279/5000000000) (-2927752191/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (56625349/39062500) (15369492479/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (864281659/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2886042477/5000000000) := isub (864281659/2500000000) (2886042477/5000000000) (isub (3765323823/2000000000) (10134087149/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3334401149/5000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (864281659/2500000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (69/128) (35/64) (351/320) (4606217/16777216) (3334401149/5000000000) (864281659/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (351/320) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (797227/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (804309/1048576) := imul_nn (797227/1048576) (804309/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (391/512) (3541/1048576) (by norm_num) hx2
  have hc2 : (1799904863/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1449273859/2000000000) := cos_encl2 _ (391/512) (isub (1799904863/2500000000) (1449273859/2000000000) (imul_nn (361148689/500000000) (7223014967/10000000000) pt62.1 hd2.1 (by norm_num)) (imul_px (-2919291/1250000000) (2919291/1250000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1722837937/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6940174861/10000000000) := sin_encl2 _ (391/512) (iadd (1722837937/2500000000) (6940174861/10000000000) (imul_nn (6915743587/10000000000) (3457891511/5000000000) pt62.2 hd2.1 (by norm_num)) (imul_px (-24391839/10000000000) (24391839/10000000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2477453197/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1002832423/2000000000) := imul_nn (2477453197/5000000000) (1002832423/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1185687767/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2401144659/5000000000) := imul_nn (1185687767/2500000000) (2401144659/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7477453197/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3002832423/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1185687767/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2401144659/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1263095/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1274377/1048576) := imul_nn (1263095/1048576) (1274377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1239/1024) (5641/1048576) (by norm_num) hx3
  have hc3 : (3480176019/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3580891861/10000000000) := cos_encl2 _ (1239/1024) (isub (3480176019/10000000000) (3580891861/10000000000) (imul_nn (706101679/2000000000) (706111897/2000000000) pt63.1 hd3.1 (by norm_num)) (imul_px (-6291547/1250000000) (6291547/1250000000) pt63.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4668446727/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9375015381/10000000000) := sin_encl2 _ (1239/1024) (iadd (4668446727/5000000000) (9375015381/10000000000) (imul_nn (2338971681/2500000000) (9356022111/10000000000) pt63.2 hd3.1 (by norm_num)) (imul_px (-1899327/1000000000) (1899327/1000000000) pt63.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (30076197/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1997655817/10000000000) := imul_nn (30076197/156250000) (1997655817/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5164212301/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5229997089/10000000000) := imul_nn (5164212301/10000000000) (5229997089/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8439891501/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4252954483/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9906963369/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10032286407/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (398491/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (398491/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3127/2048) (1765/262144) (by norm_num) hx4
  have hc4 : (371992817/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (506531611/10000000000) := cos_encl2 _ (3127/2048) (isub (371992817/10000000000) (506531611/10000000000) (imul_nn (87851447/2000000000) (439267193/10000000000) pt64.1 hd4.1 (by norm_num)) (imul_px (-33632209/5000000000) (33632209/5000000000) pt64.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993581777/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9993305119/10000000000) := sin_encl2 _ (3127/2048) (iadd (4993581777/5000000000) (9993305119/10000000000) (imul_nn (4995060557/5000000000) (9990347559/10000000000) pt64.2 hd4.1 (by norm_num)) (imul_px (-73939/250000000) (73939/250000000) pt64.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (88096053/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (242528241/10000000000) := imul_nn (88096053/5000000000) (242528241/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (473035849/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4784812349/10000000000) := imul_nn (473035849/1000000000) (4784812349/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4263993777/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17254346173/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14637321859/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3704274689/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1851105/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1867039/1048576) := imul_nn (1851105/1048576) (1867039/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3631/2048) (7967/1048576) (by norm_num) hx5
  have hc5 : (-4164441/20000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1933298471/10000000000) := cos_encl2 _ (3631/2048) (isub (-4164441/20000000) (-1933298471/10000000000) (imul_py (-2007788463/10000000000) (-501932627/2500000000) pt65.1 hd5.1 (by norm_num)) (imul_px (-74432037/10000000000) (74432037/10000000000) pt65.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (611301759/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2452905239/2500000000) := sin_encl2 _ (3631/2048) (iadd (611301759/625000000) (2452905239/2500000000) (imul_nn (9796083167/10000000000) (9796365933/10000000000) pt65.2 hd5.1 (by norm_num)) (imul_nx (-15255023/10000000000) (15255023/10000000000) pt65.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-442760673/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-405957203/5000000000) := imul_px (-442760673/5000000000) (-405957203/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2053794433/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (130395649/312500000) := imul_nn (2053794433/5000000000) (130395649/312500000) hp5 hs5 (by norm_num)
  have hS5 : (8085226881/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16442431767/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (749796429/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4747439881/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2060589/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078419/1048576) := imul_nn (2060589/1048576) (2078419/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2021/1024) (8915/1048576) (by norm_num) hx6
  have hc6 : (-1999253963/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3841937357/10000000000) := cos_encl2 _ (2021/1024) (isub (-1999253963/5000000000) (-3841937357/10000000000) (imul_py (-1960146743/5000000000) (-3920151797/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_px (-1955361/250000000) (1955361/250000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1833172851/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2308214367/2500000000) := sin_encl2 _ (2021/1024) (iadd (1833172851/2000000000) (2308214367/2500000000) (imul_nn (1149899327/1250000000) (9199527107/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_nx (-33330361/10000000000) (33330361/10000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1543495231/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-58497583/400000000) := imul_px (-1543495231/10000000000) (-58497583/400000000) hp6 hc6 (by norm_num)
  have hi6 : (3489000831/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1782023661/5000000000) := imul_nn (3489000831/10000000000) (1782023661/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (14626958531/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (117031189/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5558477889/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11276903423/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257259/1048576) := imul_nn (2238101/1048576) (2257259/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2195/1024) (9579/1048576) (by norm_num) hx7
  have hc7 : (-1374074013/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523/10000000) := cos_encl2 _ (2195/1024) (isub (-1374074013/2500000000) (-5342523/10000000) (imul_py (-1083904519/2000000000) (-5419296457/10000000000) pt67.1 hd7.1 (by norm_num)) (imul_px (-76773457/10000000000) (76773457/10000000000) pt67.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2088558349/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4226800709/5000000000) := sin_encl2 _ (2195/1024) (iadd (2088558349/2500000000) (4226800709/5000000000) (imul_nn (840374207/1000000000) (1050511593/1250000000) pt67.2 hd7.1 (by norm_num)) (imul_nx (-24754337/5000000000) (24754337/5000000000) pt67.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1954843239/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1871481423/10000000000) := imul_px (-1954843239/10000000000) (-1871481423/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (182905069/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3006654921/10000000000) := imul_nn (182905069/625000000) (3006654921/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3168028823/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13108510769/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1258019633/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25560461767/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1195729/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1195729/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4691/2048) (5167/524288) (by norm_num) hx8
  have hc8 : (-6665934217/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3258697083/5000000000) := cos_encl2 _ (4691/2048) (isub (-6665934217/10000000000) (-3258697083/5000000000) (imul_py (-1647956063/2500000000) (-6591504131/10000000000) pt68.1 hd8.1 (by norm_num)) (imul_px (-14821993/2000000000) (14821993/2000000000) pt68.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3727250627/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (474049679/625000000) := sin_encl2 _ (4691/2048) (iadd (3727250627/5000000000) (474049679/625000000) (imul_nn (1503893093/2000000000) (7519830653/10000000000) pt68.2 hd8.1 (by norm_num)) (imul_nx (-64964211/10000000000) (64964211/10000000000) pt68.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2208486123/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2124476103/10000000000) := imul_px (-2208486123/10000000000) (-2124476103/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1214972531/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1256456609/5000000000) := imul_nn (1214972531/5000000000) (1256456609/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10463629169/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5492017333/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13795168861/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5614674997/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (157947/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159301/65536) := imul_nn (157947/65536) (159301/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4957/2048) (677/65536) (by norm_num) hx9
  have hc9 : (-7578462377/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3720823281/5000000000) := cos_encl2 _ (4957/2048) (isub (-7578462377/10000000000) (-3720823281/5000000000) (imul_py (-7510254831/10000000000) (-1877463527/2500000000) pt69.1 hd9.1 (by norm_num)) (imul_px (-34103773/5000000000) (34103773/5000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1304959491/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6680314627/10000000000) := sin_encl2 _ (4957/2048) (iadd (1304959491/2000000000) (6680314627/10000000000) (imul_nn (6602379891/10000000000) (6602732191/10000000000) pt69.2 hd9.1 (by norm_num)) (imul_nx (-19395609/2500000000) (19395609/2500000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-235852201/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2276525487/10000000000) := imul_px (-235852201/1000000000) (-2276525487/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (399209169/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2079006043/10000000000) := imul_nn (399209169/2000000000) (2079006043/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8105107159/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8707509179/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29586383567/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7538095257/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2648333/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2671347/1048576) := imul_nn (2648333/1048576) (2671347/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5195/2048) (11507/1048576) (by norm_num) hx10
  have hc10 : (-4143797859/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8162274473/10000000000) := cos_encl2 _ (5195/2048) (isub (-4143797859/5000000000) (-8162274473/10000000000) (imul_py (-822518273/1000000000) (-8224687461/10000000000) pt70.1 hd10.1 (by norm_num)) (imul_px (-15603247/2500000000) (15603247/2500000000) pt70.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2798390899/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5777649423/10000000000) := sin_encl2 _ (5195/2048) (iadd (2798390899/5000000000) (5777649423/10000000000) (imul_nn (5687044381/10000000000) (142184671/250000000) pt70.2 hd10.1 (by norm_num)) (imul_nx (-90262583/10000000000) (90262583/10000000000) pt70.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2438814329/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2359111667/10000000000) := imul_px (-2438814329/10000000000) (-2359111667/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1617616913/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (340041061/2000000000) := imul_nn (1617616913/10000000000) (340041061/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (566629283/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (793549689/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (195025003/62500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31852586333/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2757955/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2781885/1048576) := imul_nn (2757955/1048576) (2781885/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2705/1024) (11965/1048576) (by norm_num) hx11
  have hc11 : (-8830573313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8720592019/10000000000) := cos_encl2 _ (2705/1024) (isub (-8830573313/10000000000) (-8720592019/10000000000) (imul_py (-8775868331/10000000000) (-8775297001/10000000000) pt71.1 hd11.1 (by norm_num)) (imul_px (-27352491/5000000000) (27352491/5000000000) pt71.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4693726173/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (122357903/250000000) := sin_encl2 _ (2705/1024) (iadd (4693726173/10000000000) (122357903/250000000) (imul_nn (479386509/1000000000) (4794177203/10000000000) pt71.2 hd11.1 (by norm_num)) (imul_nx (-100138917/10000000000) (100138917/10000000000) pt71.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1235148763/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2394252753/10000000000) := imul_px (-1235148763/5000000000) (-2394252753/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1288670171/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1369154253/10000000000) := imul_nn (1288670171/10000000000) (1369154253/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (399499413/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3954144759/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32492670651/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16610870293/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (178627/65536) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (180157/65536) := imul_nn (178627/65536) (180157/65536) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2803/1024) (765/65536) (by norm_num) hx12
  have hc12 : (-2309936123/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9147283517/10000000000) := cos_encl2 _ (2803/1024) (isub (-2309936123/2500000000) (-9147283517/10000000000) (imul_py (-9193827189/10000000000) (-459660041/500000000) pt72.1 hd12.1 (by norm_num)) (imul_px (-45917303/10000000000) (45917303/10000000000) pt72.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (765210997/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1010240397/2500000000) := sin_encl2 _ (2803/1024) (iadd (765210997/2000000000) (1010240397/2500000000) (imul_nn (245835893/625000000) (786728457/2000000000) pt72.2 hd12.1 (by norm_num)) (imul_nx (-107319303/10000000000) (107319303/10000000000) pt72.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2467999973/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1198162581/5000000000) := imul_px (-2467999973/10000000000) (-1198162581/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (20046327/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (539684463/5000000000) := imul_nn (20046327/200000000) (539684463/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (727995331/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1557819597/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33494987001/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4287638689/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2950093/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2975795/1048576) := imul_nn (2950093/1048576) (2975795/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5787/2048) (12851/1048576) (by norm_num) hx13
  have hc13 : (-4771609719/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4733176803/5000000000) := cos_encl2 _ (5787/2048) (isub (-4771609719/5000000000) (-4733176803/5000000000) (imul_py (-2376285861/2500000000) (-11880537/12500000) pt73.1 hd13.1 (by norm_num)) (imul_px (-19037997/5000000000) (19037997/5000000000) pt73.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (119603261/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (805824657/2500000000) := sin_encl2 _ (5787/2048) (iadd (119603261/400000000) (805824657/2500000000) (imul_nn (1553286707/5000000000) (3106806739/10000000000) pt73.2 hd13.1 (by norm_num)) (imul_nx (-116491889/10000000000) (116491889/10000000000) pt73.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-488588001/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2375184577/10000000000) := imul_px (-488588001/2000000000) (-2375184577/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (187558901/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (825122509/10000000000) := imul_nn (187558901/2500000000) (825122509/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-857472337/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-40868249/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6849044521/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35126232021/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3035329/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3061567/1048576) := imul_nn (3035329/1048576) (3061567/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2977/1024) (13119/1048576) (by norm_num) hx14
  have hc14 : (-1219458989/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-969680177/1000000000) := cos_encl2 _ (2977/1024) (isub (-1219458989/1250000000) (-969680177/1000000000) (imul_py (-75989199/78125000) (-972585621/1000000000) pt74.1 hd14.1 (by norm_num)) (imul_px (-726361/250000000) (726361/250000000) pt74.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1100195301/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2443956709/10000000000) := sin_encl2 _ (2977/1024) (iadd (1100195301/5000000000) (2443956709/10000000000) (imul_nn (1161041389/5000000000) (2322264533/10000000000) pt74.2 hd14.1 (by norm_num)) (imul_nx (-7605761/625000000) (7605761/625000000) pt74.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-480183143/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-116886311/500000000) := imul_px (-480183143/2000000000) (-116886311/500000000) hp14 hc14 (by norm_num)
  have hi14 : (132618747/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (75183623/1250000000) := imul_nn (132618747/2500000000) (75183623/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-4115860389/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-492983/1562500) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34775697593/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7145540201/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (389289/131072) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (392663/131072) := imul_nn (389289/131072) (392663/131072) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6109/2048) (1687/131072) (by norm_num) hx15
  have hc15 : (-2473675343/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9853207321/10000000000) := cos_encl2 _ (6109/2048) (isub (-2473675343/2500000000) (-9853207321/10000000000) (imul_py (-9874363287/10000000000) (-4936772703/5000000000) pt75.1 hd15.1 (by norm_num)) (imul_px (-4067617/2000000000) (4067617/2000000000) pt75.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (726476107/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (341452957/2000000000) := sin_encl2 _ (6109/2048) (iadd (726476107/5000000000) (341452957/2000000000) (imul_nn (1580043057/10000000000) (790086971/5000000000) pt75.2 hd15.1 (by norm_num)) (imul_nx (-127090843/10000000000) (127090843/10000000000) pt75.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1173747009/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2288709613/10000000000) := imul_px (-1173747009/5000000000) (-2288709613/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (84373179/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (8100889/200000000) := imul_nn (84373179/2500000000) (8100889/200000000) hp15 hs15 (by norm_num)
  have hS15 : (-6463354407/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5443800813/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35113190309/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7226549091/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp77 rp78 h1 h2
  have hx16 : (3188911/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3216209/1048576) := imul_nn (3188911/1048576) (3216209/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6255/2048) (13649/1048576) (by norm_num) hx16
  have hc16 : (-1994639501/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-994963103/1000000000) := cos_encl2 _ (6255/2048) (isub (-1994639501/2000000000) (-994963103/1000000000) (imul_py (-4980918119/5000000000) (-9960992297/10000000000) pt76.1 hd16.1 (by norm_num)) (imul_px (-11361267/10000000000) (11361267/10000000000) pt76.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (47557/640000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (501246277/5000000000) := sin_encl2 _ (6255/2048) (iadd (47557/640000) (501246277/5000000000) (imul_nn (872748367/10000000000) (109102789/1250000000) pt76.2 hd16.1 (by norm_num)) (imul_nx (-64835121/5000000000) (64835121/5000000000) pt76.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2286366961/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2232085021/10000000000) := imul_px (-2286366961/10000000000) (-2232085021/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (166701011/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (28727821/1250000000) := imul_nn (166701011/10000000000) (28727821/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-1093715171/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3837942917/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (881997283/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (36362568023/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp80 rp81 h1 h2
  have hx17 : (3258639/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3286769/1048576) := imul_nn (3258639/1048576) (3286769/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (799/256) (14065/1048576) (by norm_num) hx17
  have hc17 : (-10000648463/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4997125111/5000000000) := cos_encl2 _ (799/256) (isub (-10000648463/10000000000) (-4997125111/5000000000) (imul_py (-9997899049/10000000000) (-2499249909/2500000000) pt79.1 hd17.1 (by norm_num)) (imul_px (-1374707/5000000000) (1374707/5000000000) pt79.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (70850127/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (42385099/1250000000) := sin_encl2 _ (799/256) (iadd (70850127/10000000000) (42385099/1250000000) (imul_nn (204956239/10000000000) (5124367/250000000) pt79.2 hd17.1 (by norm_num)) (imul_nx (-130963/9765625) (130963/9765625) pt79.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2219997351/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-217000633/1000000000) := imul_px (-2219997351/10000000000) (-217000633/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (15383367/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (15054193/2000000000) := imul_nn (15383367/10000000000) (15054193/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-10969718719/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2461473041/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (35295274687/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (9109459747/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (4538340919/10000000000) (102841113/200000000) hM hS17 (by norm_num)
  have e2 := imul_nn (19357252211/5000000000) (40309359381/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-37739954967/10000000000) (-3689010761/1000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (2756445187/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (8561307421/10000000000) := iadd (2756445187/5000000000) (8561307421/10000000000) (iadd (43252845341/10000000000) (45451415031/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12135251333/10000000000) (-10799712967/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-8540118513/5000000000) (-4067228919/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (261517239/10000000000) (255921281/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1427028969/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (300950341/500000000) := isub (1427028969/5000000000) (300950341/500000000) (isub (4133664343/10000000000) (6280524059/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2756445187/5000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1427028969/5000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (17/32) (69/128) (177/160) (465537/2097152) (2756445187/5000000000) (1427028969/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (351/320) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2 : (797227/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (804309/1048576) := imul_nn (797227/1048576) (804309/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (391/512) (3541/1048576) (by norm_num) hx2
  have hc2 : (1799904863/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1449273859/2000000000) := cos_encl2 _ (391/512) (isub (1799904863/2500000000) (1449273859/2000000000) (imul_nn (361148689/500000000) (7223014967/10000000000) pt62.1 hd2.1 (by norm_num)) (imul_px (-2919291/1250000000) (2919291/1250000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1722837937/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6940174861/10000000000) := sin_encl2 _ (391/512) (iadd (1722837937/2500000000) (6940174861/10000000000) (imul_nn (6915743587/10000000000) (3457891511/5000000000) pt62.2 hd2.1 (by norm_num)) (imul_px (-24391839/10000000000) (24391839/10000000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (308009193/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (498708263/1000000000) := imul_nn (308009193/625000000) (498708263/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (58964219/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4776354073/10000000000) := imul_nn (58964219/125000000) (4776354073/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (933009193/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1498708263/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (58964219/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4776354073/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (1263095/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1274377/1048576) := imul_nn (1263095/1048576) (1274377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1239/1024) (5641/1048576) (by norm_num) hx3
  have hc3 : (3480176019/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3580891861/10000000000) := cos_encl2 _ (1239/1024) (isub (3480176019/10000000000) (3580891861/10000000000) (imul_nn (706101679/2000000000) (706111897/2000000000) pt63.1 hd3.1 (by norm_num)) (imul_px (-6291547/1250000000) (6291547/1250000000) pt63.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4668446727/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9375015381/10000000000) := sin_encl2 _ (1239/1024) (iadd (4668446727/5000000000) (9375015381/10000000000) (imul_nn (2338971681/2500000000) (9356022111/10000000000) pt63.2 hd3.1 (by norm_num)) (imul_px (-1899327/1000000000) (1899327/1000000000) pt63.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (954213209/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (396116671/2000000000) := imul_nn (954213209/5000000000) (396116671/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5120078419/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2592650119/5000000000) := imul_nn (5120078419/10000000000) (2592650119/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8418286753/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3393533197/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9837215939/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9961654311/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4 : (398491/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (398491/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3127/2048) (1765/262144) (by norm_num) hx4
  have hc4 : (371992817/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (506531611/10000000000) := cos_encl2 _ (3127/2048) (isub (371992817/10000000000) (506531611/10000000000) (imul_nn (87851447/2000000000) (439267193/10000000000) pt64.1 hd4.1 (by norm_num)) (imul_px (-33632209/5000000000) (33632209/5000000000) pt64.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993581777/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9993305119/10000000000) := sin_encl2 _ (3127/2048) (iadd (4993581777/5000000000) (9993305119/10000000000) (imul_nn (4995060557/5000000000) (9990347559/10000000000) pt64.2 hd4.1 (by norm_num)) (imul_px (-73939/250000000) (73939/250000000) pt64.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (87147081/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (14994733/625000000) := imul_nn (87147081/5000000000) (14994733/625000000) hp4 hc4 (by norm_num)
  have hi4 : (2339701501/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4733270383/10000000000) := imul_nn (2339701501/5000000000) (4733270383/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4252716917/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17207581713/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14516618941/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7347462347/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5 : (1851105/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1867039/1048576) := imul_nn (1851105/1048576) (1867039/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3631/2048) (7967/1048576) (by norm_num) hx5
  have hc5 : (-4164441/20000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1933298471/10000000000) := cos_encl2 _ (3631/2048) (isub (-4164441/20000000) (-1933298471/10000000000) (imul_py (-2007788463/10000000000) (-501932627/2500000000) pt65.1 hd5.1 (by norm_num)) (imul_px (-74432037/10000000000) (74432037/10000000000) pt65.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (611301759/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2452905239/2500000000) := sin_encl2 _ (3631/2048) (iadd (611301759/625000000) (2452905239/2500000000) (imul_nn (9796083167/10000000000) (9796365933/10000000000) pt65.2 hd5.1 (by norm_num)) (imul_nx (-15255023/10000000000) (15255023/10000000000) pt65.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-437228407/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-801769473/10000000000) := imul_px (-437228407/5000000000) (-801769473/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4056264227/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2060261821/5000000000) := imul_nn (4056264227/10000000000) (2060261821/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8068205427/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (205072653/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (580402599/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1175965521/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp50 rp51 h1 h2
  have hx6 : (2060589/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078419/1048576) := imul_nn (2060589/1048576) (2078419/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2021/1024) (8915/1048576) (by norm_num) hx6
  have hc6 : (-1999253963/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3841937357/10000000000) := cos_encl2 _ (2021/1024) (isub (-1999253963/5000000000) (-3841937357/10000000000) (imul_py (-1960146743/5000000000) (-3920151797/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_px (-1955361/250000000) (1955361/250000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1833172851/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2308214367/2500000000) := sin_encl2 _ (2021/1024) (iadd (1833172851/2000000000) (2308214367/2500000000) (imul_nn (1149899327/1250000000) (9199527107/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_nx (-33330361/10000000000) (33330361/10000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-304407921/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1442110797/10000000000) := imul_px (-304407921/2000000000) (-1442110797/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (215031353/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3514504657/10000000000) := imul_nn (215031353/625000000) (3514504657/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14614371249/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14963701443/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1375836551/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22329952993/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257259/1048576) := imul_nn (2238101/1048576) (2257259/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2195/1024) (9579/1048576) (by norm_num) hx7
  have hc7 : (-1374074013/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523/10000000) := cos_encl2 _ (2195/1024) (isub (-1374074013/2500000000) (-5342523/10000000) (imul_py (-1083904519/2000000000) (-5419296457/10000000000) pt67.1 hd7.1 (by norm_num)) (imul_px (-76773457/10000000000) (76773457/10000000000) pt67.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2088558349/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4226800709/5000000000) := sin_encl2 _ (2195/1024) (iadd (2088558349/2500000000) (4226800709/5000000000) (imul_nn (840374207/1000000000) (1050511593/1250000000) pt67.2 hd7.1 (by norm_num)) (imul_nx (-24754337/5000000000) (24754337/5000000000) pt67.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-481337409/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1843245739/10000000000) := imul_px (-481337409/2500000000) (-1843245739/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2882328277/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2961292161/10000000000) := imul_nn (2882328277/10000000000) (2961292161/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12689021613/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1640056963/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24895713093/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12645622577/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp54 rp55 h1 h2
  have hx8 : (1195729/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1195729/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4691/2048) (5167/524288) (by norm_num) hx8
  have hc8 : (-6665934217/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3258697083/5000000000) := cos_encl2 _ (4691/2048) (isub (-6665934217/10000000000) (-3258697083/5000000000) (imul_py (-1647956063/2500000000) (-6591504131/10000000000) pt68.1 hd8.1 (by norm_num)) (imul_px (-14821993/2000000000) (14821993/2000000000) pt68.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3727250627/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (474049679/625000000) := sin_encl2 _ (4691/2048) (iadd (3727250627/5000000000) (474049679/625000000) (imul_nn (1503893093/2000000000) (7519830653/10000000000) pt68.2 hd8.1 (by norm_num)) (imul_nx (-64964211/10000000000) (64964211/10000000000) pt68.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-543224429/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1045120643/5000000000) := imul_px (-543224429/2500000000) (-1045120643/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1195393887/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1236209577/5000000000) := imul_nn (1195393887/5000000000) (1236209577/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10516123897/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5515107209/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27286500867/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6940916077/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp56 rp57 h1 h2
  have hx9 : (157947/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159301/65536) := imul_nn (157947/65536) (159301/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4957/2048) (677/65536) (by norm_num) hx9
  have hc9 : (-7578462377/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3720823281/5000000000) := cos_encl2 _ (4957/2048) (isub (-7578462377/10000000000) (-3720823281/5000000000) (imul_py (-7510254831/10000000000) (-1877463527/2500000000) pt69.1 hd9.1 (by norm_num)) (imul_px (-34103773/5000000000) (34103773/5000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1304959491/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6680314627/10000000000) := sin_encl2 _ (4957/2048) (iadd (1304959491/2000000000) (6680314627/10000000000) (imul_nn (6602379891/10000000000) (6602732191/10000000000) pt69.2 hd9.1 (by norm_num)) (imul_nx (-19395609/2500000000) (19395609/2500000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2318382017/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1118890183/5000000000) := imul_px (-2318382017/10000000000) (-1118890183/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (981037161/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2043623169/10000000000) := imul_nn (981037161/5000000000) (2043623169/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (204943547/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2198108513/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29248575189/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29807287477/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10 : (2648333/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2671347/1048576) := imul_nn (2648333/1048576) (2671347/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5195/2048) (11507/1048576) (by norm_num) hx10
  have hc10 : (-4143797859/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8162274473/10000000000) := cos_encl2 _ (5195/2048) (isub (-4143797859/5000000000) (-8162274473/10000000000) (imul_py (-822518273/1000000000) (-8224687461/10000000000) pt70.1 hd10.1 (by norm_num)) (imul_px (-15603247/2500000000) (15603247/2500000000) pt70.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2798390899/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5777649423/10000000000) := sin_encl2 _ (5195/2048) (iadd (2798390899/5000000000) (5777649423/10000000000) (imul_nn (5687044381/10000000000) (142184671/250000000) pt70.2 hd10.1 (by norm_num)) (imul_nx (-90262583/10000000000) (90262583/10000000000) pt70.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-598833817/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2317052923/10000000000) := imul_px (-598833817/2500000000) (-2317052923/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (317755539/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1669894129/10000000000) := imul_nn (317755539/2000000000) (1669894129/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1450601653/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6475381129/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7709338221/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15738590803/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp60 rp61 h1 h2
  have hx11 : (2757955/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2781885/1048576) := imul_nn (2757955/1048576) (2781885/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2705/1024) (11965/1048576) (by norm_num) hx11
  have hc11 : (-8830573313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8720592019/10000000000) := cos_encl2 _ (2705/1024) (isub (-8830573313/10000000000) (-8720592019/10000000000) (imul_py (-8775868331/10000000000) (-8775297001/10000000000) pt71.1 hd11.1 (by norm_num)) (imul_px (-27352491/5000000000) (27352491/5000000000) pt71.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4693726173/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (122357903/250000000) := sin_encl2 _ (2705/1024) (iadd (4693726173/10000000000) (122357903/250000000) (imul_nn (479386509/1000000000) (4794177203/10000000000) pt71.2 hd11.1 (by norm_num)) (imul_nx (-100138917/10000000000) (100138917/10000000000) pt71.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2424450929/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-469963427/2000000000) := imul_px (-2424450929/10000000000) (-469963427/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (10118027/80000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (167967991/1250000000) := imul_nn (10118027/80000000) (167967991/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (3377955683/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2062781997/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32102106259/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16410462767/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12 : (178627/65536) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (180157/65536) := imul_nn (178627/65536) (180157/65536) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2803/1024) (765/65536) (by norm_num) hx12
  have hc12 : (-2309936123/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9147283517/10000000000) := cos_encl2 _ (2803/1024) (isub (-2309936123/2500000000) (-9147283517/10000000000) (imul_py (-9193827189/10000000000) (-459660041/500000000) pt72.1 hd12.1 (by norm_num)) (imul_px (-45917303/10000000000) (45917303/10000000000) pt72.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (765210997/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1010240397/2500000000) := sin_encl2 _ (2803/1024) (iadd (765210997/2000000000) (1010240397/2500000000) (imul_nn (245835893/625000000) (786728457/2000000000) pt72.2 hd12.1 (by norm_num)) (imul_nx (-107319303/10000000000) (107319303/10000000000) pt72.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-151284377/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-587563233/2500000000) := imul_px (-151284377/625000000) (-587563233/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (491522807/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (132327113/1250000000) := imul_nn (491522807/5000000000) (132327113/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (957405651/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (887655531/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33085151873/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16939771219/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-818307443/10000000000) (-86764887/2000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (907256899/250000000) (37479243823/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-453853131/156250000) (-1762689699/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6425368133/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (2210596051/2500000000) := iadd (6425368133/10000000000) (2210596051/2500000000) (iadd (35471968517/10000000000) (9261354847/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1050154323/10000000000) (1963937863/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-15616351593/10000000000) (-7495854721/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (1474568421/1250000000) (396981339/312500000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3338460917/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (722967761/1250000000) := isub (3338460917/10000000000) (722967761/1250000000) (isub (3208372753/2000000000) (1098768091/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6425368133/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3338460917/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (69/128) (35/64) (177/160) (4395153/16777216) (6425368133/10000000000) (3338460917/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (87/80) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2 : (197493/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199307/262144) := imul_nn (197493/262144) (199307/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (775/1024) (907/262144) (by norm_num) hx2
  have hc2 : (1811580361/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7293878427/10000000000) := cos_encl2 _ (775/1024) (isub (1811580361/2500000000) (7293878427/10000000000) (imul_nn (7270078177/10000000000) (3635060847/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-23756733/10000000000) (23756733/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (273642021/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6891399857/10000000000) := sin_encl2 _ (775/1024) (iadd (273642021/400000000) (6891399857/10000000000) (imul_nn (6866204641/10000000000) (6866245741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6288529/2500000000) (6288529/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2466663659/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (499266963/1000000000) := imul_nn (2466663659/5000000000) (499266963/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (931483421/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (943434501/2000000000) := imul_nn (931483421/2000000000) (943434501/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7466663659/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1499266963/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (931483421/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (943434501/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp86 rp87 h1 h2
  have hx3 : (1252391/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1263577/1048576) := imul_nn (1252391/1048576) (1263577/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2457/2048) (5593/1048576) (by norm_num) hx3
  have hc3 : (3576548013/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1838008173/5000000000) := cos_encl2 _ (2457/2048) (isub (3576548013/10000000000) (1838008173/5000000000) (imul_nn (1813128193/5000000000) (3626307973/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49708373/10000000000) (49708373/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1162481741/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9338671231/10000000000) := sin_encl2 _ (2457/2048) (iadd (1162481741/1250000000) (9338671231/10000000000) (imul_nn (4659598147/5000000000) (1863865773/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9671183/5000000000) (9671183/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1944512589/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2015820603/10000000000) := imul_nn (1944512589/10000000000) (2015820603/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5056183499/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1280264021/2500000000) := imul_nn (5056183499/10000000000) (1280264021/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16877839907/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17008490233/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2428400151/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9838228589/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4 : (395207/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (398649/262144) := imul_nn (395207/262144) (398649/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3101/2048) (1721/262144) (by norm_num) hx4
  have hc4 : (62562637/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (78950581/1250000000) := cos_encl2 _ (3101/2048) (isub (62562637/1250000000) (78950581/1250000000) (imul_nn (141511693/2500000000) (141514743/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16386419/2500000000) (16386419/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9980034619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9987682239/10000000000) := sin_encl2 _ (3101/2048) (iadd (9980034619/10000000000) (9987682239/10000000000) (imul_nn (199675017/200000000) (1247995751/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3716231/10000000000) (3716231/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (3624681/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (29593333/1000000000) := imul_nn (3624681/156250000) (29593333/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4625692737/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2339824503/5000000000) := imul_nn (4625692737/10000000000) (2339824503/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17109819491/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17304423563/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14339293341/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2903575519/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5 : (458821/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (462779/262144) := imul_nn (458821/262144) (462779/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (225/128) (1979/262144) (by norm_num) hx5
  have hc5 : (-9667279/50000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1785049779/10000000000) := cos_encl2 _ (225/128) (isub (-9667279/50000000) (-1785049779/10000000000) (imul_py (-1859279281/10000000000) (-929613149/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74176519/10000000000) (74176519/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9811317629/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4919835041/5000000000) := sin_encl2 _ (225/128) (iadd (9811317629/10000000000) (4919835041/5000000000) (imul_nn (491267693/500000000) (9825633851/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-14036231/10000000000) (14036231/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-801835297/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-91379817/1250000000) := imul_px (-801835297/10000000000) (-91379817/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (4018067933/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1020167461/2500000000) := imul_nn (4018067933/10000000000) (1020167461/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (8153992097/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16573385027/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9178680637/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18598547439/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp92 rp93 h1 h2
  have hx6 : (1021595/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1030501/524288) := imul_nn (1021595/524288) (1030501/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (501/256) (4453/524288) (by norm_num) hx6
  have hc6 : (-769142243/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-368822041/1000000000) := cos_encl2 _ (501/256) (isub (-769142243/2000000000) (-368822041/1000000000) (imul_py (-3013627/8000000) (-30135183/80000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-15735493/2000000000) (15735493/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9231010259/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9295334407/10000000000) := sin_encl2 _ (501/256) (iadd (9231010259/10000000000) (9295334407/10000000000) (imul_nn (1157875659/1250000000) (4631669697/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-31995013/10000000000) (31995013/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1443528501/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-682583707/5000000000) := imul_px (-1443528501/10000000000) (-682583707/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (427098743/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (436137797/1250000000) := imul_nn (427098743/1250000000) (436137797/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (14864455693/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15208217613/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10887075609/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4417529963/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7 : (554743/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (559625/262144) := imul_nn (554743/262144) (559625/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4353/2048) (2441/262144) (by norm_num) hx7
  have hc7 : (-5345969759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-324214453/625000000) := cos_encl2 _ (4353/2048) (isub (-5345969759/10000000000) (-324214453/625000000) (imul_py (-329175917/625000000) (-1053317267/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-79155087/10000000000) (79155087/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4225607909/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8549670097/10000000000) := sin_encl2 _ (4353/2048) (iadd (4225607909/5000000000) (8549670097/10000000000) (imul_nn (850025869/1000000000) (340025089/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6130359/1250000000) (6130359/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-922218257/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1762734281/10000000000) := imul_px (-922218257/5000000000) (-1762734281/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2871796681/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1474879621/5000000000) := imul_nn (2871796681/10000000000) (1474879621/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13020019179/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3361370833/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24645947899/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25037409057/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8 : (592735/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (597921/262144) := imul_nn (592735/262144) (597921/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4651/2048) (2593/262144) (by norm_num) hx8
  have hc8 : (-6519346357/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6367747701/10000000000) := cos_encl2 _ (4651/2048) (isub (-6519346357/10000000000) (-6367747701/10000000000) (imul_py (-3221852323/5000000000) (-1610847353/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-75641711/10000000000) (75641711/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (758302271/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7710872757/10000000000) := sin_encl2 _ (4651/2048) (iadd (758302271/1000000000) (7710872757/10000000000) (imul_nn (191169017/250000000) (7647134787/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-6373797/1000000000) (6373797/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2090869331/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2009337659/10000000000) := imul_px (-2090869331/10000000000) (-2009337659/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (239281671/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1236506429/5000000000) := imul_nn (239281671/1000000000) (1236506429/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1366143731/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11436145673/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27038764609/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5502084383/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-5182003509/10000000000) (-4866887041/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (229723879/78125000) (30175494039/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-2090869331/1250000000) (-2009337659/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (1499139671/2000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (4616952863/5000000000) := iadd (1499139671/2000000000) (4616952863/5000000000) (iadd (24222653003/10000000000) (12654303499/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11885450459/10000000000) (6272011143/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-12465659931/10000000000) (-1505087483/1250000000) hM hI8 (by norm_num)
  have f3 := icmul (239281671/125000000) (1236506429/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4142047459/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (5867148537/10000000000) := isub (4142047459/10000000000) (5867148537/10000000000) (isub (23926150323/10000000000) (25009682217/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1499139671/2000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4142047459/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (35/64) (71/128) (351/320) (5380749/16777216) (1499139671/2000000000) (4142047459/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (87/80) ≤ t) (h4 : t ≤ (351/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (351/320) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp98 rp99 h1 h2
  have hx2 : (197493/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199307/262144) := imul_nn (197493/262144) (199307/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (775/1024) (907/262144) (by norm_num) hx2
  have hc2 : (1811580361/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7293878427/10000000000) := cos_encl2 _ (775/1024) (isub (1811580361/2500000000) (7293878427/10000000000) (imul_nn (7270078177/10000000000) (3635060847/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-23756733/10000000000) (23756733/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (273642021/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6891399857/10000000000) := sin_encl2 _ (775/1024) (iadd (273642021/400000000) (6891399857/10000000000) (imul_nn (6866204641/10000000000) (6866245741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6288529/2500000000) (6288529/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2453342123/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (993141299/2000000000) := imul_nn (2453342123/5000000000) (993141299/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4632264121/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (938339441/2000000000) := imul_nn (4632264121/10000000000) (938339441/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7453342123/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2993141299/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4632264121/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (938339441/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp100 rp101 h1 h2
  have hx3 : (1252391/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1263577/1048576) := imul_nn (1252391/1048576) (1263577/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2457/2048) (5593/1048576) (by norm_num) hx3
  have hc3 : (3576548013/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1838008173/5000000000) := cos_encl2 _ (2457/2048) (isub (3576548013/10000000000) (1838008173/5000000000) (imul_nn (1813128193/5000000000) (3626307973/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49708373/10000000000) (49708373/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1162481741/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9338671231/10000000000) := sin_encl2 _ (2457/2048) (iadd (1162481741/1250000000) (9338671231/10000000000) (imul_nn (4659598147/5000000000) (1863865773/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9671183/5000000000) (9671183/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (481973611/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (999296523/5000000000) := imul_nn (481973611/2500000000) (999296523/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5012972467/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5077290637/10000000000) := imul_nn (5012972467/10000000000) (5077290637/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1683457869/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16964299541/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2411309147/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4884493921/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4 : (395207/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (398649/262144) := imul_nn (395207/262144) (398649/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3101/2048) (1721/262144) (by norm_num) hx4
  have hc4 : (62562637/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (78950581/1250000000) := cos_encl2 _ (3101/2048) (isub (62562637/1250000000) (78950581/1250000000) (imul_nn (141511693/2500000000) (141514743/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16386419/2500000000) (16386419/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9980034619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9987682239/10000000000) := sin_encl2 _ (3101/2048) (iadd (9980034619/10000000000) (9987682239/10000000000) (imul_nn (199675017/200000000) (1247995751/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3716231/10000000000) (3716231/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (229480691/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (292745569/10000000000) := imul_nn (229480691/10000000000) (292745569/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4575864589/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (925848069/2000000000) := imul_nn (4575864589/10000000000) (925848069/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (17064059381/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1725704511/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14221101177/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14398228187/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp104 rp105 h1 h2
  have hx5 : (458821/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (462779/262144) := imul_nn (458821/262144) (462779/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (225/128) (1979/262144) (by norm_num) hx5
  have hc5 : (-9667279/50000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1785049779/10000000000) := cos_encl2 _ (225/128) (isub (-9667279/50000000) (-1785049779/10000000000) (imul_py (-1859279281/10000000000) (-929613149/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74176519/10000000000) (74176519/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9811317629/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4919835041/5000000000) := sin_encl2 _ (225/128) (iadd (9811317629/10000000000) (4919835041/5000000000) (imul_nn (491267693/500000000) (9825633851/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-14036231/10000000000) (14036231/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-791816421/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-360952059/5000000000) := imul_px (-791816421/10000000000) (-360952059/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1983930837/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4029682159/10000000000) := imul_nn (1983930837/5000000000) (4029682159/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (203403037/125000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (129180789/78125000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18188962851/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9213955173/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6 : (1021595/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1030501/524288) := imul_nn (1021595/524288) (1030501/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (501/256) (4453/524288) (by norm_num) hx6
  have hc6 : (-769142243/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-368822041/1000000000) := cos_encl2 _ (501/256) (isub (-769142243/2000000000) (-368822041/1000000000) (imul_py (-3013627/8000000) (-30135183/80000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-15735493/2000000000) (15735493/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9231010259/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9295334407/10000000000) := sin_encl2 _ (501/256) (iadd (9231010259/10000000000) (9295334407/10000000000) (imul_nn (1157875659/1250000000) (4631669697/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-31995013/10000000000) (31995013/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-711731307/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-336547703/2500000000) := imul_px (-711731307/5000000000) (-336547703/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3369294623/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1720300911/5000000000) := imul_nn (3369294623/10000000000) (1720300911/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7424390173/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (759447509/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10779128737/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2733564021/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp108 rp109 h1 h2
  have hx7 : (554743/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (559625/262144) := imul_nn (554743/262144) (559625/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4353/2048) (2441/262144) (by norm_num) hx7
  have hc7 : (-5345969759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-324214453/625000000) := cos_encl2 _ (4353/2048) (isub (-5345969759/10000000000) (-324214453/625000000) (imul_py (-329175917/625000000) (-1053317267/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-79155087/10000000000) (79155087/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4225607909/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8549670097/10000000000) := sin_encl2 _ (4353/2048) (iadd (4225607909/5000000000) (8549670097/10000000000) (imul_nn (850025869/1000000000) (340025089/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6130359/1250000000) (6130359/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1816608641/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1736139183/10000000000) := imul_px (-1816608641/10000000000) (-1736139183/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2828468701/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2905254851/10000000000) := imul_nn (2828468701/10000000000) (2905254851/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2606434341/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13452810997/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (975469047/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24773767019/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2995352449/5000000000) (-71269689/125000000) hM hS7 (by norm_num)
  have e2 := imul_nn (5304112943/2000000000) (27173725699/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-12716260487/10000000000) (-12152974281/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (781359933/1000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4659588149/5000000000) := iadd (781359933/1000000000) (4659588149/5000000000) (iadd (20529859817/10000000000) (21472150579/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14172486729/10000000000) (14756052063/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-5516034063/5000000000) (-10669192701/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (19799280907/10000000000) (20336783957/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4504895473/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (2994419641/5000000000) := isub (4504895473/10000000000) (2994419641/5000000000) (isub (2484167943/1000000000) (25788120189/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (781359933/1000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4504895473/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (71/128) (9/16) (351/320) (5701049/16777216) (781359933/1000000000) (4504895473/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (351/320) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2 : (797227/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (804309/1048576) := imul_nn (797227/1048576) (804309/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (391/512) (3541/1048576) (by norm_num) hx2
  have hc2 : (1799904863/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1449273859/2000000000) := cos_encl2 _ (391/512) (isub (1799904863/2500000000) (1449273859/2000000000) (imul_nn (361148689/500000000) (7223014967/10000000000) pt62.1 hd2.1 (by norm_num)) (imul_px (-2919291/1250000000) (2919291/1250000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1722837937/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6940174861/10000000000) := sin_encl2 _ (391/512) (iadd (1722837937/2500000000) (6940174861/10000000000) (imul_nn (6915743587/10000000000) (3457891511/5000000000) pt62.2 hd2.1 (by norm_num)) (imul_px (-24391839/10000000000) (24391839/10000000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2450766199/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (992029913/2000000000) := imul_nn (2450766199/5000000000) (992029913/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4691662397/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2375279531/5000000000) := imul_nn (4691662397/10000000000) (2375279531/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7450766199/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2992029913/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4691662397/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2375279531/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp86 rp87 h1 h2
  have hx3 : (1263095/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1274377/1048576) := imul_nn (1263095/1048576) (1274377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1239/1024) (5641/1048576) (by norm_num) hx3
  have hc3 : (3480176019/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3580891861/10000000000) := cos_encl2 _ (1239/1024) (isub (3480176019/10000000000) (3580891861/10000000000) (imul_nn (706101679/2000000000) (706111897/2000000000) pt63.1 hd3.1 (by norm_num)) (imul_px (-6291547/1250000000) (6291547/1250000000) pt63.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4668446727/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9375015381/10000000000) := sin_encl2 _ (1239/1024) (iadd (4668446727/5000000000) (9375015381/10000000000) (imul_nn (2338971681/2500000000) (9356022111/10000000000) pt63.2 hd3.1 (by norm_num)) (imul_px (-1899327/1000000000) (1899327/1000000000) pt63.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (94605833/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1963657099/10000000000) := imul_nn (94605833/500000000) (1963657099/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5076321303/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (64262327/125000000) := imul_nn (5076321303/10000000000) (64262327/125000000) hp3 hs3 (by norm_num)
  have hS3 : (8396824529/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2115475833/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (97679837/100000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4945772611/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4 : (398491/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (398491/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3127/2048) (1765/262144) (by norm_num) hx4
  have hc4 : (371992817/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (506531611/10000000000) := cos_encl2 _ (3127/2048) (isub (371992817/10000000000) (506531611/10000000000) (imul_nn (87851447/2000000000) (439267193/10000000000) pt64.1 hd4.1 (by norm_num)) (imul_px (-33632209/5000000000) (33632209/5000000000) pt64.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993581777/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9993305119/10000000000) := sin_encl2 _ (3127/2048) (iadd (4993581777/5000000000) (9993305119/10000000000) (imul_nn (4995060557/5000000000) (9990347559/10000000000) pt64.2 hd4.1 (by norm_num)) (imul_px (-73939/250000000) (73939/250000000) pt64.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (172416683/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (47466271/2000000000) := imul_nn (172416683/10000000000) (47466271/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (28931231/62500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4682283561/10000000000) := imul_nn (28931231/62500000) (4682283561/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16966065741/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17161138019/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (719849033/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14573828783/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5 : (1851105/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1867039/1048576) := imul_nn (1851105/1048576) (1867039/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3631/2048) (7967/1048576) (by norm_num) hx5
  have hc5 : (-4164441/20000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1933298471/10000000000) := cos_encl2 _ (3631/2048) (isub (-4164441/20000000) (-1933298471/10000000000) (imul_py (-2007788463/10000000000) (-501932627/2500000000) pt65.1 hd5.1 (by norm_num)) (imul_px (-74432037/10000000000) (74432037/10000000000) pt65.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (611301759/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2452905239/2500000000) := sin_encl2 _ (3631/2048) (iadd (611301759/625000000) (2452905239/2500000000) (imul_nn (9796083167/10000000000) (9796365933/10000000000) pt65.2 hd5.1 (by norm_num)) (imul_nx (-15255023/10000000000) (15255023/10000000000) pt65.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-863530417/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-197937853/2500000000) := imul_px (-863530417/10000000000) (-197937853/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4005581453/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4069037419/10000000000) := imul_nn (4005581453/10000000000) (4069037419/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4025633831/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16369386607/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18402562113/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9321433101/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp92 rp93 h1 h2
  have hx6 : (2060589/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078419/1048576) := imul_nn (2060589/1048576) (2078419/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2021/1024) (8915/1048576) (by norm_num) hx6
  have hc6 : (-1999253963/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3841937357/10000000000) := cos_encl2 _ (2021/1024) (isub (-1999253963/5000000000) (-3841937357/10000000000) (imul_py (-1960146743/5000000000) (-3920151797/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_px (-1955361/250000000) (1955361/250000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1833172851/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2308214367/2500000000) := sin_encl2 _ (2021/1024) (iadd (1833172851/2000000000) (2308214367/2500000000) (imul_nn (1149899327/1250000000) (9199527107/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_nx (-33330361/10000000000) (33330361/10000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1500882367/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1422064601/10000000000) := imul_px (-1500882367/10000000000) (-1422064601/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1696338317/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1732825497/5000000000) := imul_nn (1696338317/5000000000) (1732825497/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (14601652957/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7473661003/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21795238747/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5527129299/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257259/1048576) := imul_nn (2238101/1048576) (2257259/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2195/1024) (9579/1048576) (by norm_num) hx7
  have hc7 : (-1374074013/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523/10000000) := cos_encl2 _ (2195/1024) (isub (-1374074013/2500000000) (-5342523/10000000) (imul_py (-1083904519/2000000000) (-5419296457/10000000000) pt67.1 hd7.1 (by norm_num)) (imul_px (-76773457/10000000000) (76773457/10000000000) pt67.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2088558349/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4226800709/5000000000) := sin_encl2 _ (2195/1024) (iadd (2088558349/2500000000) (4226800709/5000000000) (imul_nn (840374207/1000000000) (1050511593/1250000000) pt67.2 hd7.1 (by norm_num)) (imul_nx (-24754337/5000000000) (24754337/5000000000) pt67.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-29629707/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-56732369/312500000) := imul_px (-29629707/156250000) (-56732369/312500000) hp7 hc7 (by norm_num)
  have hi7 : (283884121/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (583322833/2000000000) := imul_nn (283884121/1000000000) (583322833/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (12705351709/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6565943099/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24634079957/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25025131361/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8 : (1195729/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1195729/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4691/2048) (5167/524288) (by norm_num) hx8
  have hc8 : (-6665934217/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3258697083/5000000000) := cos_encl2 _ (4691/2048) (isub (-6665934217/10000000000) (-3258697083/5000000000) (imul_py (-1647956063/2500000000) (-6591504131/10000000000) pt68.1 hd8.1 (by norm_num)) (imul_px (-14821993/2000000000) (14821993/2000000000) pt68.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3727250627/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (474049679/625000000) := sin_encl2 _ (4691/2048) (iadd (3727250627/5000000000) (474049679/625000000) (imul_nn (1503893093/2000000000) (7519830653/10000000000) pt68.2 hd8.1 (by norm_num)) (imul_nx (-64964211/10000000000) (64964211/10000000000) pt68.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2137882643/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2056558481/10000000000) := imul_px (-2137882643/10000000000) (-2056558481/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (588065467/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1216288727/5000000000) := imul_nn (588065467/2500000000) (1216288727/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (5283734533/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11075327717/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1079453673/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5491541763/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9 : (157947/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159301/65536) := imul_nn (157947/65536) (159301/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4957/2048) (677/65536) (by norm_num) hx9
  have hc9 : (-7578462377/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3720823281/5000000000) := cos_encl2 _ (4957/2048) (isub (-7578462377/10000000000) (-3720823281/5000000000) (imul_py (-7510254831/10000000000) (-1877463527/2500000000) pt69.1 hd9.1 (by norm_num)) (imul_px (-34103773/5000000000) (34103773/5000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1304959491/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6680314627/10000000000) := sin_encl2 _ (4957/2048) (iadd (1304959491/2000000000) (6680314627/10000000000) (imul_nn (6602379891/10000000000) (6602732191/10000000000) pt69.2 hd9.1 (by norm_num)) (imul_nx (-19395609/2500000000) (19395609/2500000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2278924561/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2199694813/10000000000) := imul_px (-2278924561/10000000000) (-2199694813/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (385736221/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1004420971/5000000000) := imul_nn (385736221/2000000000) (1004420971/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1657708901/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1109454113/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2891502293/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29466550757/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-100544279/250000000) (-1845496237/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (1982260361/625000000) (1303894871/400000000) hT hI9 (by norm_num)
  have e3 := icmul (-20510321049/10000000000) (-19797253317/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7184073567/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (284660187/312500000) := iadd (7184073567/10000000000) (284660187/312500000) (iadd (3461799327/1250000000) (28906379301/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9091497253/10000000000) (9818668901/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-3338007703/2500000000) (-3219055287/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (3471625989/2000000000) (9039788739/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3888140923/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (726571221/1250000000) := isub (3888140923/10000000000) (726571221/1250000000) (isub (21967718401/10000000000) (23170699713/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7184073567/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3888140923/10000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (35/64) (71/128) (177/160) (157659/524288) (7184073567/10000000000) (3888140923/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (351/320) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp98 rp99 h1 h2
  have hx2 : (797227/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (804309/1048576) := imul_nn (797227/1048576) (804309/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (391/512) (3541/1048576) (by norm_num) hx2
  have hc2 : (1799904863/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1449273859/2000000000) := cos_encl2 _ (391/512) (isub (1799904863/2500000000) (1449273859/2000000000) (imul_nn (361148689/500000000) (7223014967/10000000000) pt62.1 hd2.1 (by norm_num)) (imul_px (-2919291/1250000000) (2919291/1250000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1722837937/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6940174861/10000000000) := sin_encl2 _ (391/512) (iadd (1722837937/2500000000) (6940174861/10000000000) (imul_nn (6915743587/10000000000) (3457891511/5000000000) pt62.2 hd2.1 (by norm_num)) (imul_px (-24391839/10000000000) (24391839/10000000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2437530519/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (616670257/1250000000) := imul_nn (2437530519/5000000000) (616670257/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4666324467/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (944980691/2000000000) := imul_nn (4666324467/10000000000) (944980691/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7437530519/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1866670257/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4666324467/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (944980691/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp100 rp101 h1 h2
  have hx3 : (1263095/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1274377/1048576) := imul_nn (1263095/1048576) (1274377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1239/1024) (5641/1048576) (by norm_num) hx3
  have hc3 : (3480176019/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3580891861/10000000000) := cos_encl2 _ (1239/1024) (isub (3480176019/10000000000) (3580891861/10000000000) (imul_nn (706101679/2000000000) (706111897/2000000000) pt63.1 hd3.1 (by norm_num)) (imul_px (-6291547/1250000000) (6291547/1250000000) pt63.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4668446727/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9375015381/10000000000) := sin_encl2 _ (1239/1024) (iadd (4668446727/5000000000) (9375015381/10000000000) (imul_nn (2338971681/2500000000) (9356022111/10000000000) pt63.2 hd3.1 (by norm_num)) (imul_px (-1899327/1000000000) (1899327/1000000000) pt63.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1875946299/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1946875339/10000000000) := imul_nn (1875946299/10000000000) (1946875339/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (503293817/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5097050387/10000000000) := imul_nn (503293817/1000000000) (5097050387/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16751007337/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3376047479/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9699262637/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4910976921/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4 : (398491/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (398491/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3127/2048) (1765/262144) (by norm_num) hx4
  have hc4 : (371992817/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (506531611/10000000000) := cos_encl2 _ (3127/2048) (isub (371992817/10000000000) (506531611/10000000000) (imul_nn (87851447/2000000000) (439267193/10000000000) pt64.1 hd4.1 (by norm_num)) (imul_px (-33632209/5000000000) (33632209/5000000000) pt64.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993581777/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9993305119/10000000000) := sin_encl2 _ (3127/2048) (iadd (4993581777/5000000000) (9993305119/10000000000) (imul_nn (4995060557/5000000000) (9990347559/10000000000) pt64.2 hd4.1 (by norm_num)) (imul_px (-73939/250000000) (73939/250000000) pt64.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (42639851/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3668357/156250000) := imul_nn (42639851/2500000000) (3668357/156250000) hp4 hc4 (by norm_num)
  have hi4 : (4579133219/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2315923261/5000000000) := imul_nn (4579133219/10000000000) (2315923261/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16921566741/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17115012243/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (892399741/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3613450091/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp104 rp105 h1 h2
  have hx5 : (1851105/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1867039/1048576) := imul_nn (1851105/1048576) (1867039/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3631/2048) (7967/1048576) (by norm_num) hx5
  have hc5 : (-4164441/20000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1933298471/10000000000) := cos_encl2 _ (3631/2048) (isub (-4164441/20000000) (-1933298471/10000000000) (imul_py (-2007788463/10000000000) (-501932627/2500000000) pt65.1 hd5.1 (by norm_num)) (imul_px (-74432037/10000000000) (74432037/10000000000) pt65.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (611301759/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2452905239/2500000000) := sin_encl2 _ (3631/2048) (iadd (611301759/625000000) (2452905239/2500000000) (imul_nn (9796083167/10000000000) (9796365933/10000000000) pt65.2 hd5.1 (by norm_num)) (imul_nx (-15255023/10000000000) (15255023/10000000000) pt65.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-106592583/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-39092919/500000000) := imul_px (-106592583/1250000000) (-39092919/500000000) hp5 hc5 (by norm_num)
  have hi5 : (1977765607/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4018195081/10000000000) := imul_nn (1977765607/5000000000) (4018195081/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16068826077/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16333153863/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1823392707/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3694399089/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6 : (2060589/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078419/1048576) := imul_nn (2060589/1048576) (2078419/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2021/1024) (8915/1048576) (by norm_num) hx6
  have hc6 : (-1999253963/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3841937357/10000000000) := cos_encl2 _ (2021/1024) (isub (-1999253963/5000000000) (-3841937357/10000000000) (imul_py (-1960146743/5000000000) (-3920151797/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_px (-1955361/250000000) (1955361/250000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1833172851/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2308214367/2500000000) := sin_encl2 _ (2021/1024) (iadd (1833172851/2000000000) (2308214367/2500000000) (imul_nn (1149899327/1250000000) (9199527107/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_nx (-33330361/10000000000) (33330361/10000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-370004807/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-175287137/1250000000) := imul_px (-370004807/2500000000) (-175287137/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (1672758251/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (854369107/2500000000) := imul_nn (1672758251/5000000000) (854369107/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (14588806849/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14930856767/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5394860893/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21889471873/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp108 rp109 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257259/1048576) := imul_nn (2238101/1048576) (2257259/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2195/1024) (9579/1048576) (by norm_num) hx7
  have hc7 : (-1374074013/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523/10000000) := cos_encl2 _ (2195/1024) (isub (-1374074013/2500000000) (-5342523/10000000) (imul_py (-1083904519/2000000000) (-5419296457/10000000000) pt67.1 hd7.1 (by norm_num)) (imul_px (-76773457/10000000000) (76773457/10000000000) pt67.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2088558349/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4226800709/5000000000) := sin_encl2 _ (2195/1024) (iadd (2088558349/2500000000) (4226800709/5000000000) (imul_nn (840374207/1000000000) (1050511593/1250000000) pt67.2 hd7.1 (by norm_num)) (imul_nx (-24754337/5000000000) (24754337/5000000000) pt67.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-466922717/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-89402279/500000000) := imul_px (-466922717/2500000000) (-89402279/500000000) hp7 hc7 (by norm_num)
  have hi7 : (2796010443/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2872609849/10000000000) := imul_nn (2796010443/10000000000) (2872609849/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12721115981/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13142811187/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4875090803/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12381040861/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8 : (1195729/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1195729/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4691/2048) (5167/524288) (by norm_num) hx8
  have hc8 : (-6665934217/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3258697083/5000000000) := cos_encl2 _ (4691/2048) (isub (-6665934217/10000000000) (-3258697083/5000000000) (imul_py (-1647956063/2500000000) (-6591504131/10000000000) pt68.1 hd8.1 (by norm_num)) (imul_px (-14821993/2000000000) (14821993/2000000000) pt68.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3727250627/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (474049679/625000000) := sin_encl2 _ (4691/2048) (iadd (3727250627/5000000000) (474049679/625000000) (imul_nn (1503893093/2000000000) (7519830653/10000000000) pt68.2 hd8.1 (by norm_num)) (imul_nx (-64964211/10000000000) (64964211/10000000000) pt68.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1051716081/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-505854591/2500000000) := imul_px (-1051716081/5000000000) (-505854591/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2314356681/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2393378173/10000000000) := imul_nn (2314356681/10000000000) (2393378173/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10617683819/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11119392823/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3336226337/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5431091979/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-4951604617/10000000000) (-464523667/1000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (29275386107/10000000000) (30040727509/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1051716081/625000000) (-505854591/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3748162097/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9208143927/10000000000) := iadd (3748162097/5000000000) (9208143927/10000000000) (iadd (2432378149/1000000000) (25395490839/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5823135969/5000000000) (12300828311/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-2418533147/2000000000) (-11676792179/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (2314356681/1250000000) (2393378173/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4176038733/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (2939320299/5000000000) := isub (4176038733/10000000000) (2939320299/5000000000) (isub (23323064117/10000000000) (12196747023/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3748162097/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4176038733/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (71/128) (9/16) (177/160) (2647021/8388608) (3748162097/5000000000) (4176038733/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (87/80) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  rcases le_total σ (35/64) with g1 | g1
  · 
    rcases le_total t (351/320) with g2 | g2
    · 
      rcases le_total σ (69/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (69/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (351/320) with g5 | g5
    · 
      rcases le_total σ (71/128) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (71/128) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (87/80) ≤ |s.im| → |s.im| ≤ (177/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c54
end EM

#print axioms EM.RB_T120_c54.zeta_ne_zero_rect
