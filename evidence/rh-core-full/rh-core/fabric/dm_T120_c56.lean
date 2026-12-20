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

namespace RB_T120_c56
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

theorem pt0 : ((717897073/1000000000) ≤ Real.cos (1577/2048) ∧ Real.cos (1577/2048) ≤ (7178970731/10000000000)) ∧ ((6961492601/10000000000) ≤ Real.sin (1577/2048) ∧ Real.sin (1577/2048) ≤ (3480746301/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3429853571/10000000000) ≤ Real.cos (625/512) ∧ Real.cos (625/512) ≤ (857463393/2500000000)) ∧ ((3757363/4000000) ≤ Real.sin (625/512) ∧ Real.sin (625/512) ≤ (9393407501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((6150483/200000000) ≤ Real.cos (1577/1024) ∧ Real.cos (1577/1024) ≤ (307524151/10000000000)) ∧ ((4997635163/5000000000) ≤ Real.sin (1577/1024) ∧ Real.sin (1577/1024) ≤ (9995270327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-538959407/2500000000) ≤ Real.cos (1831/1024) ∧ Real.cos (1831/1024) ≤ (-2155837627/10000000000)) ∧ ((1220606689/1250000000) ≤ Real.sin (1831/1024) ∧ Real.sin (1831/1024) ≤ (9764853513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2038465921/5000000000) ≤ Real.cos (4077/2048) ∧ Real.cos (4077/2048) ≤ (-4076931841/10000000000)) ∧ ((9131189777/10000000000) ≤ Real.sin (4077/2048) ∧ Real.sin (4077/2048) ≤ (4565594889/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5570461661/10000000000) ≤ Real.cos (4427/2048) ∧ Real.cos (4427/2048) ≤ (-278523083/500000000)) ∧ ((8304815283/10000000000) ≤ Real.sin (4427/2048) ∧ Real.sin (4427/2048) ≤ (2076203821/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1684357339/2500000000) ≤ Real.cos (4731/2048) ∧ Real.cos (4731/2048) ≤ (-1347485871/2000000000)) ∧ ((3694829011/5000000000) ≤ Real.sin (4731/2048) ∧ Real.sin (4731/2048) ≤ (7389658023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3822036847/5000000000) ≤ Real.cos (4999/2048) ∧ Real.cos (4999/2048) ≤ (-7644073693/10000000000)) ∧ ((5036981/7812500) ≤ Real.sin (4999/2048) ∧ Real.sin (4999/2048) ≤ (6447335681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-521591567/625000000) ≤ Real.cos (5239/2048) ∧ Real.cos (5239/2048) ≤ (-8345465071/10000000000)) ∧ ((2754687493/5000000000) ≤ Real.sin (5239/2048) ∧ Real.sin (5239/2048) ≤ (5509374987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((1426927447/2000000000) ≤ Real.cos (795/1024) ∧ Real.cos (795/1024) ≤ (1783659309/2500000000)) ∧ ((1401384337/2000000000) ≤ Real.sin (795/1024) ∧ Real.sin (795/1024) ≤ (3503460843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((3333355829/10000000000) ≤ Real.cos (2521/2048) ∧ Real.cos (2521/2048) ≤ (333335583/1000000000)) ∧ ((4714041231/5000000000) ≤ Real.sin (2521/2048) ∧ Real.sin (2521/2048) ≤ (9428082463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((8786383/500000000) ≤ Real.cos (3181/2048) ∧ Real.cos (3181/2048) ≤ (175727661/10000000000)) ∧ ((999845587/1000000000) ≤ Real.sin (3181/2048) ∧ Real.sin (3181/2048) ≤ (9998455871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-2303392857/10000000000) ≤ Real.cos (3693/2048) ∧ Real.cos (3693/2048) ≤ (-287924107/1250000000)) ∧ ((9731103809/10000000000) ≤ Real.sin (3693/2048) ∧ Real.sin (3693/2048) ≤ (973110381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-1056988771/2500000000) ≤ Real.cos (4111/2048) ∧ Real.cos (4111/2048) ≤ (-4227955083/10000000000)) ∧ ((1132781393/1250000000) ≤ Real.sin (4111/2048) ∧ Real.sin (4111/2048) ≤ (1812450229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-572358721/1000000000) ≤ Real.cos (4465/2048) ∧ Real.cos (4465/2048) ≤ (-5723587209/10000000000)) ∧ ((8200033503/10000000000) ≤ Real.sin (4465/2048) ∧ Real.sin (4465/2048) ≤ (256251047/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-215014513/312500000) ≤ Real.cos (4771/2048) ∧ Real.cos (4771/2048) ≤ (-1376092883/2000000000)) ∧ ((145133331/200000000) ≤ Real.sin (4771/2048) ∧ Real.sin (4771/2048) ≤ (7256666551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-3887338899/5000000000) ≤ Real.cos (5041/2048) ∧ Real.cos (5041/2048) ≤ (-7774677797/10000000000)) ∧ ((3144613853/5000000000) ≤ Real.sin (5041/2048) ∧ Real.sin (5041/2048) ≤ (6289227707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-2115473869/2500000000) ≤ Real.cos (5283/2048) ∧ Real.cos (5283/2048) ≤ (-338475819/400000000)) ∧ ((5328820223/10000000000) ≤ Real.sin (5283/2048) ∧ Real.sin (5283/2048) ≤ (5203926/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-4491153041/5000000000) ≤ Real.cos (2751/1024) ∧ Real.cos (2751/1024) ≤ (-8982306081/10000000000)) ∧ ((1098811217/2500000000) ≤ Real.sin (2751/1024) ∧ Real.sin (2751/1024) ≤ (4395244869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (177/160) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (100499/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100499/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1577/2048) (429/131072) (by norm_num) hx2
  have hc2 : (178903681/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (900219471/1250000000) := cos_encl2 _ (1577/2048) (isub (178903681/250000000) (900219471/1250000000) (imul_nn (7178932277/10000000000) (7178970731/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-22785037/10000000000) (22785037/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1734489617/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6984989447/10000000000) := sin_encl2 _ (1577/2048) (iadd (1734489617/2500000000) (6984989447/10000000000) (imul_nn (6961455313/10000000000) (3480746301/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-4699369/2000000000) (4699369/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2435968163/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2464805773/5000000000) := imul_nn (2435968163/5000000000) (2464805773/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (590424057/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2390617353/5000000000) := imul_nn (590424057/1250000000) (2390617353/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7435968163/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7464805773/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (590424057/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2390617353/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (159297/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (160703/131072) := imul_nn (159297/131072) (160703/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (625/512) (703/131072) (by norm_num) hx3
  have hc3 : (3379423031/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3480234779/10000000000) := cos_encl2 _ (625/512) (isub (3379423031/10000000000) (3480234779/10000000000) (imul_nn (1714902119/5000000000) (857463393/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-50381207/10000000000) (50381207/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9374876493/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9411803399/10000000000) := sin_encl2 _ (625/512) (iadd (9374876493/10000000000) (9411803399/10000000000) (imul_nn (9393272391/10000000000) (9393407501/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9197949/5000000000) (9197949/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (918669427/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (954229839/5000000000) := imul_nn (918669427/5000000000) (954229839/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5096972081/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5161159641/10000000000) := imul_nn (5096972081/10000000000) (5161159641/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (835463759/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2104758903/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9820364537/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9942394347/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (100499/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (101357/65536) := imul_nn (100499/65536) (101357/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1577/1024) (429/65536) (by norm_num) hx4
  have hc4 : (60522079/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (93238349/2500000000) := cos_encl2 _ (1577/1024) (isub (60522079/2500000000) (93238349/2500000000) (imul_nn (307517561/10000000000) (307524151/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-13085849/2000000000) (13085849/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1998608623/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997283387/10000000000) := sin_encl2 _ (1577/1024) (iadd (1998608623/2000000000) (9997283387/10000000000) (imul_nn (399802247/400000000) (9995270327/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100653/500000000) (100653/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (112206641/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (34948869/2000000000) := imul_nn (112206641/10000000000) (34948869/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (926344421/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4684147547/10000000000) := imul_nn (926344421/2000000000) (4684147547/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16821481821/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17012815569/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7226043321/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7313270947/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1866927/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1882961/1048576) := imul_nn (1866927/1048576) (1882961/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1831/1024) (8017/1048576) (by norm_num) hx5
  have hc5 : (-2230495861/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2081116383/10000000000) := cos_encl2 _ (1831/1024) (isub (-2230495861/10000000000) (-2081116383/10000000000) (imul_py (-538959407/2500000000) (-269471827/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74658233/10000000000) (74658233/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (487404271/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9781336201/10000000000) := sin_encl2 _ (1831/1024) (iadd (487404271/500000000) (9781336201/10000000000) (imul_nn (2441142027/2500000000) (9764853513/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-128771/78125000) (128771/78125000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-4625113/50000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-852287869/10000000000) := imul_px (-4625113/50000000) (-852287869/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (798434439/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4056477843/10000000000) := imul_nn (798434439/2000000000) (4056477843/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15896459221/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (161605277/100000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18444258837/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18683019737/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1039209/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1048215/524288) := imul_nn (1039209/524288) (1048215/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4077/2048) (4503/524288) (by norm_num) hx6
  have hc6 : (-2077678861/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-999588897/2500000000) := cos_encl2 _ (4077/2048) (isub (-2077678861/5000000000) (-999588897/2500000000) (imul_py (-2038465921/5000000000) (-1019195367/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-1960647/250000000) (1960647/250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9095837069/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4583102847/5000000000) := sin_encl2 _ (4077/2048) (iadd (9095837069/10000000000) (4583102847/5000000000) (imul_nn (1826170597/2000000000) (4565594889/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-8753979/2500000000) (8753979/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-779878801/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1479961649/10000000000) := imul_px (-779878801/5000000000) (-1479961649/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3366756591/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (107519767/312500000) := imul_nn (3366756591/10000000000) (107519767/312500000) hp6 hs6 (by norm_num)
  have hS6 : (14336701619/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14680566051/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5452753857/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22123652281/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (282111/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (284545/131072) := imul_nn (282111/131072) (284545/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4427/2048) (1217/131072) (by norm_num) hx7
  have hc7 : (-88243307/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1373277889/2500000000) := cos_encl2 _ (4427/2048) (isub (-88243307/156250000) (-1373277889/2500000000) (imul_py (-5570461661/10000000000) (-5570221543/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-77109987/10000000000) (77109987/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8252735713/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8356536871/10000000000) := sin_encl2 _ (4427/2048) (iadd (8252735713/10000000000) (8356536871/10000000000) (imul_nn (83044573/100000000) (2076203821/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-51721587/10000000000) (51721587/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-974246753/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-186660711/1000000000) := imul_px (-974246753/5000000000) (-186660711/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1402175707/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2883125499/10000000000) := imul_nn (1402175707/5000000000) (2883125499/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12388208113/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12813958941/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12307683421/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1250338889/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (301497/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (301497/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4731/2048) (1287/131072) (by norm_num) hx8
  have hc8 : (-1702497159/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1332909057/2000000000) := cos_encl2 _ (4731/2048) (isub (-1702497159/2500000000) (-1332909057/2000000000) (imul_py (-1684357339/2500000000) (-1347420913/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-906991/125000000) (906991/125000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1830786691/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (149116261/200000000) := sin_encl2 _ (4731/2048) (iadd (1830786691/2500000000) (149116261/200000000) (imul_nn (7389301791/10000000000) (7389658023/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-66155027/10000000000) (66155027/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-436816687/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1051495949/5000000000) := imul_px (-436816687/2000000000) (-1051495949/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (288851633/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (298901339/1250000000) := imul_nn (288851633/1250000000) (298901339/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (5102062339/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10710967043/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13463089953/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6849497123/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (159289/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (160647/65536) := imul_nn (159289/65536) (160647/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4999/2048) (679/65536) (by norm_num) hx9
  have hc9 : (-96385909/125000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-947108049/1250000000) := cos_encl2 _ (4999/2048) (isub (-96385909/125000000) (-947108049/1250000000) (imul_py (-3822036847/5000000000) (-3821831709/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-33399513/5000000000) (33399513/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3183895773/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631633443/2500000000) := sin_encl2 _ (4999/2048) (iadd (3183895773/5000000000) (1631633443/2500000000) (imul_nn (6446989637/10000000000) (6447335681/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-79198091/10000000000) (79198091/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-463748353/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-559916047/2500000000) := imul_px (-463748353/2000000000) (-559916047/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (941135669/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1962598397/10000000000) := imul_nn (941135669/5000000000) (1962598397/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7885382913/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1694260571/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7202112811/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29360586889/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2693767/1048576) := imul_nn (2670969/1048576) (2693767/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5239/2048) (11399/1048576) (by norm_num) hx10
  have hc10 : (-4202678561/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285079899/10000000000) := cos_encl2 _ (5239/2048) (isub (-4202678561/5000000000) (-8285079899/10000000000) (imul_py (-521591567/625000000) (-8344971949/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1197841/200000000) (1197841/200000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5418326447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (87501531/156250000) := sin_encl2 _ (5239/2048) (iadd (5418326447/10000000000) (87501531/156250000) (imul_nn (1377262361/2500000000) (5509374987/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-90722997/10000000000) (90722997/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-298257517/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-577496017/2500000000) := imul_px (-298257517/1250000000) (-577496017/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (377674323/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (794860371/5000000000) := imul_nn (377674323/2500000000) (794860371/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (5499322777/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6161318787/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3789893567/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30950307631/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-348980947/1250000000) (-1224458587/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (33540558067/10000000000) (34528936951/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-298257517/125000000) (-577496017/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6888109131/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (8980179097/10000000000) := iadd (6888109131/10000000000) (8980179097/10000000000) (iadd (30748710491/10000000000) (32080019777/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3041812911/5000000000) (859215159/1250000000) hT hS10 (by norm_num)
  have f2 := imul_py (-7012179073/5000000000) (-1687686979/1250000000) hM hI10 (by norm_num)
  have f3 := icmul (377674323/250000000) (794860371/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1843957117/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (2895553249/5000000000) := isub (1843957117/5000000000) (2895553249/5000000000) (isub (9792560827/5000000000) (10449039709/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6888109131/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1843957117/5000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (35/64) (71/128) (357/320) (4762611/16777216) (6888109131/10000000000) (1843957117/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (177/160) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (100499/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100499/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1577/2048) (429/131072) (by norm_num) hx2
  have hc2 : (178903681/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (900219471/1250000000) := cos_encl2 _ (1577/2048) (isub (178903681/250000000) (900219471/1250000000) (imul_nn (7178932277/10000000000) (7178970731/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-22785037/10000000000) (22785037/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1734489617/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6984989447/10000000000) := sin_encl2 _ (1577/2048) (iadd (1734489617/2500000000) (6984989447/10000000000) (imul_nn (6961455313/10000000000) (3480746301/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-4699369/2000000000) (4699369/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4845624803/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4902988959/10000000000) := imul_nn (4845624803/10000000000) (4902988959/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1174470791/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (951082687/2000000000) := imul_nn (1174470791/2500000000) (951082687/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14845624803/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14902988959/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1174470791/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (951082687/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (159297/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (160703/131072) := imul_nn (159297/131072) (160703/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (625/512) (703/131072) (by norm_num) hx3
  have hc3 : (3379423031/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3480234779/10000000000) := cos_encl2 _ (625/512) (isub (3379423031/10000000000) (3480234779/10000000000) (imul_nn (1714902119/5000000000) (857463393/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-50381207/10000000000) (50381207/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9374876493/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9411803399/10000000000) := sin_encl2 _ (625/512) (iadd (9374876493/10000000000) (9411803399/10000000000) (imul_nn (9393272391/10000000000) (9393407501/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9197949/5000000000) (9197949/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (910818317/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (946074823/5000000000) := imul_nn (910818317/5000000000) (946074823/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5053412463/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2558525731/5000000000) := imul_nn (5053412463/10000000000) (2558525731/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16667261437/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3359027721/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9751295627/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9872464897/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (100499/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (101357/65536) := imul_nn (100499/65536) (101357/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1577/1024) (429/65536) (by norm_num) hx4
  have hc4 : (60522079/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (93238349/2500000000) := cos_encl2 _ (1577/1024) (isub (60522079/2500000000) (93238349/2500000000) (imul_nn (307517561/10000000000) (307524151/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-13085849/2000000000) (13085849/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1998608623/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997283387/10000000000) := sin_encl2 _ (1577/1024) (iadd (1998608623/2000000000) (9997283387/10000000000) (imul_nn (399802247/400000000) (9995270327/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100653/500000000) (100653/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (55498973/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (172862019/10000000000) := imul_nn (55498973/5000000000) (172862019/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4581829009/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4633690429/10000000000) := imul_nn (4581829009/10000000000) (4633690429/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16778259383/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1060500039/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3583281159/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7253077663/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (1866927/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1882961/1048576) := imul_nn (1866927/1048576) (1882961/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1831/1024) (8017/1048576) (by norm_num) hx5
  have hc5 : (-2230495861/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2081116383/10000000000) := cos_encl2 _ (1831/1024) (isub (-2230495861/10000000000) (-2081116383/10000000000) (imul_py (-538959407/2500000000) (-269471827/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74658233/10000000000) (74658233/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (487404271/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9781336201/10000000000) := sin_encl2 _ (1831/1024) (iadd (487404271/500000000) (9781336201/10000000000) (imul_nn (2441142027/2500000000) (9764853513/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-128771/78125000) (128771/78125000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-913464507/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-841638427/10000000000) := imul_px (-913464507/10000000000) (-841638427/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3942289507/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (801158487/2000000000) := imul_nn (3942289507/10000000000) (801158487/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (3966198719/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16126362197/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18275414143/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18511947761/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp35 rp36 h1 h2
  have hx6 : (1039209/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1048215/524288) := imul_nn (1039209/524288) (1048215/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4077/2048) (4503/524288) (by norm_num) hx6
  have hc6 : (-2077678861/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-999588897/2500000000) := cos_encl2 _ (4077/2048) (isub (-2077678861/5000000000) (-999588897/2500000000) (imul_py (-2038465921/5000000000) (-1019195367/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-1960647/250000000) (1960647/250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9095837069/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4583102847/5000000000) := sin_encl2 _ (4077/2048) (iadd (9095837069/10000000000) (4583102847/5000000000) (imul_nn (1826170597/2000000000) (4565594889/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-8753979/2500000000) (8753979/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1538076063/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1459389341/10000000000) := imul_px (-1538076063/10000000000) (-1459389341/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1659978381/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (848201437/2500000000) := imul_nn (1659978381/5000000000) (848201437/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (14326718813/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1833371607/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4319074181/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21904753509/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7 : (282111/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (284545/131072) := imul_nn (282111/131072) (284545/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4427/2048) (1217/131072) (by norm_num) hx7
  have hc7 : (-88243307/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1373277889/2500000000) := cos_encl2 _ (4427/2048) (isub (-88243307/156250000) (-1373277889/2500000000) (imul_py (-5570461661/10000000000) (-5570221543/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-77109987/10000000000) (77109987/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8252735713/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8356536871/10000000000) := sin_encl2 _ (4427/2048) (iadd (8252735713/10000000000) (8356536871/10000000000) (imul_nn (83044573/100000000) (2076203821/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-51721587/10000000000) (51721587/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1919095677/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1838444839/10000000000) := imul_px (-1919095677/10000000000) (-1838444839/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2762041009/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1419813221/5000000000) := imul_nn (2762041009/10000000000) (1419813221/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (387738223/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12828528017/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12178705957/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24744379951/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp39 rp40 h1 h2
  have hx8 : (301497/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (301497/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4731/2048) (1287/131072) (by norm_num) hx8
  have hc8 : (-1702497159/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1332909057/2000000000) := cos_encl2 _ (4731/2048) (isub (-1702497159/2500000000) (-1332909057/2000000000) (imul_py (-1684357339/2500000000) (-1347420913/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-906991/125000000) (906991/125000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1830786691/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (149116261/200000000) := sin_encl2 _ (4731/2048) (iadd (1830786691/2500000000) (149116261/200000000) (imul_nn (7389301791/10000000000) (7389658023/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-66155027/10000000000) (66155027/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2148888461/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2069103537/10000000000) := imul_px (-2148888461/10000000000) (-2069103537/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2273575799/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2352678027/10000000000) := imul_nn (2273575799/10000000000) (2352678027/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (410349387/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (67246403/62500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26630987713/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13548528989/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-2395653107/5000000000) (-224409821/500000000) hM hS8 (by norm_num)
  have e2 := imul_nn (29460530157/10000000000) (30230155307/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-2148888461/1250000000) (-2069103537/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (1495623251/2000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9189130591/10000000000) := iadd (1495623251/2000000000) (9189130591/10000000000) (iadd (24669223943/10000000000) (25741958887/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5674362617/5000000000) (1500435367/1250000000) hT hS8 (by norm_num)
  have f2 := imul_py (-12066658631/10000000000) (-2912764281/2500000000) hM hI8 (by norm_num)
  have f3 := icmul (2273575799/1250000000) (2352678027/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (2089179071/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (235261407/400000000) := isub (2089179071/5000000000) (235261407/400000000) (isub (11499891179/5000000000) (24070141567/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1495623251/2000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2089179071/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (71/128) (9/16) (357/320) (2647021/8388608) (1495623251/2000000000) (2089179071/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (357/320) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (405245/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/524288) := imul_nn (405245/524288) (408835/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (795/1024) (1795/524288) (by norm_num) hx2
  have hc2 : (3555302943/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (715862677/1000000000) := cos_encl2 _ (795/1024) (isub (3555302943/5000000000) (715862677/1000000000) (imul_nn (356729771/500000000) (1783659309/2500000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-11994767/5000000000) (11994767/5000000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3491226913/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3515674239/5000000000) := sin_encl2 _ (795/1024) (iadd (3491226913/5000000000) (3515674239/5000000000) (imul_nn (3503440309/5000000000) (3503460843/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-3053349/1250000000) (3053349/1250000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4840931573/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (612511211/1250000000) := imul_nn (4840931573/10000000000) (612511211/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (475368509/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (192518701/400000000) := imul_nn (475368509/1000000000) (192518701/400000000) hp2 hs2 (by norm_num)
  have hS2 : (14840931573/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1862511211/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (475368509/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (192518701/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1285175/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296329/1048576) := imul_nn (1285175/1048576) (1296329/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2521/2048) (5577/1048576) (by norm_num) hx3
  have hc3 : (3283164089/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3383500423/10000000000) := cos_encl2 _ (2521/2048) (isub (3283164089/10000000000) (3383500423/10000000000) (imul_nn (1666654341/5000000000) (333335583/1000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-50144593/10000000000) (50144593/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1882044037/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9445811389/10000000000) := sin_encl2 _ (2521/2048) (iadd (1882044037/2000000000) (9445811389/10000000000) (imul_nn (9427949111/10000000000) (9428082463/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-8864463/5000000000) (8864463/5000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (178500439/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1855413367/10000000000) := imul_nn (178500439/1000000000) (1855413367/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5116187887/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1035961727/2000000000) := imul_nn (5116187887/10000000000) (1035961727/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16625935963/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3351100611/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9869872977/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (62454851/62500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1621711/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1635633/1048576) := imul_nn (1621711/1048576) (1635633/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3181/2048) (6961/1048576) (by norm_num) hx4
  have hc4 : (3417149/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6052567/250000000) := cos_encl2 _ (3181/2048) (isub (3417149/312500000) (6052567/250000000) (imul_nn (175723787/10000000000) (175727661/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-66375019/10000000000) (66375019/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499853449/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499905611/2500000000) := sin_encl2 _ (3181/2048) (iadd (499853449/500000000) (2499905611/2500000000) (imul_nn (9998235553/10000000000) (9998455871/10000000000) pt43.2 hd4.1 (by norm_num)) (imul_px (-1166573/10000000000) (1166573/10000000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (50682569/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (28358821/2500000000) := imul_nn (50682569/10000000000) (28358821/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (579198509/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2342621747/5000000000) := imul_nn (579198509/1250000000) (2342621747/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4169154633/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16868938339/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14503461049/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7339009827/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (474721/262144) := imul_nn (470687/262144) (474721/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3693/2048) (2017/262144) (by norm_num) hx5
  have hc5 : (-594566587/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1114225591/5000000000) := cos_encl2 _ (3693/2048) (isub (-594566587/2500000000) (-1114225591/5000000000) (imul_py (-2303392857/10000000000) (-2303324673/10000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-74873491/10000000000) (74873491/10000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9713092893/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4874413339/5000000000) := sin_encl2 _ (3693/2048) (iadd (9713092893/10000000000) (4874413339/5000000000) (imul_nn (9730815761/10000000000) (973110381/1000000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-4430717/2500000000) (4430717/2500000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-986305403/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-228156619/2500000000) := imul_px (-986305403/10000000000) (-228156619/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1988920783/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4042995619/10000000000) := imul_nn (1988920783/5000000000) (4042995619/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15690313129/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15956311863/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3696260523/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18721015273/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1048009/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1056823/524288) := imul_nn (1048009/524288) (1056823/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4111/2048) (4407/524288) (by norm_num) hx6
  have hc6 : (-4304129517/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-830326257/2000000000) := cos_encl2 _ (4111/2048) (isub (-4304129517/10000000000) (-830326257/2000000000) (imul_py (-1056988771/2500000000) (-2113902859/5000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-76174433/10000000000) (76174433/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9026392133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4548895003/5000000000) := sin_encl2 _ (4111/2048) (iadd (9026392133/10000000000) (4548895003/5000000000) (imul_nn (4530965497/5000000000) (1812450229/2000000000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-35538861/10000000000) (35538861/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1615600673/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1536695511/10000000000) := imul_px (-1615600673/10000000000) (-1536695511/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3341052063/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (341495199/1000000000) := imul_nn (3341052063/10000000000) (341495199/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1759339057/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (450613011/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10911177339/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22135967263/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2276359/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2295801/1048576) := imul_nn (2276359/1048576) (2295801/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4465/2048) (9721/1048576) (by norm_num) hx7
  have hc7 : (-5799606999/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2823660731/5000000000) := cos_encl2 _ (4465/2048) (isub (-5799606999/10000000000) (-2823660731/5000000000) (imul_py (-572358721/1000000000) (-5723341251/10000000000) pt46.1 hd7.1 (by norm_num)) (imul_px (-76019789/10000000000) (76019789/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (31822733/39062500) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8253094981/10000000000) := sin_encl2 _ (4465/2048) (iadd (31822733/39062500) (8253094981/10000000000) (imul_nn (65597449/80000000) (256251047/312500000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-53061477/10000000000) (53061477/10000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2000947891/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-959504489/5000000000) := imul_px (-2000947891/10000000000) (-959504489/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (692073063/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1423718279/5000000000) := imul_nn (692073063/2500000000) (1423718279/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2414752913/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6250303687/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2459064693/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24983403821/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1216247/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1216247/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4771/2048) (5129/524288) (by norm_num) hx8
  have hc8 : (-695145487/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-85114309/125000000) := cos_encl2 _ (4771/2048) (isub (-695145487/1000000000) (-85114309/125000000) (imul_py (-215014513/312500000) (-3440067587/5000000000) pt47.1 hd8.1 (by norm_num)) (imul_px (-35495227/5000000000) (35495227/5000000000) pt47.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (179725229/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3661988349/5000000000) := sin_encl2 _ (4771/2048) (iadd (179725229/250000000) (3661988349/5000000000) (imul_nn (7256319307/10000000000) (7256666551/10000000000) pt47.2 hd8.1 (by norm_num)) (imul_nx (-67310147/10000000000) (67310147/10000000000) pt47.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2229454151/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2148620133/10000000000) := imul_px (-2229454151/10000000000) (-2148620133/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2268486051/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (234892847/1000000000) := imul_nn (2268486051/10000000000) (234892847/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (4922155207/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10351987241/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26859132981/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27332332291/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (160627/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (161997/65536) := imul_nn (160627/65536) (161997/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5041/2048) (685/65536) (by norm_num) hx9
  have hc9 : (-1960103627/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1541703279/2000000000) := cos_encl2 _ (5041/2048) (isub (-1960103627/2500000000) (-1541703279/2000000000) (imul_py (-3887338899/5000000000) (-1554850621/2000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-6573671/1000000000) (6573671/1000000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6207621121/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6370490743/10000000000) := sin_encl2 _ (5041/2048) (iadd (6207621121/10000000000) (6370490743/10000000000) (imul_nn (6288884157/10000000000) (6289227707/10000000000) pt48.2 hd9.1 (by norm_num)) (imul_nx (-20315759/2500000000) (20315759/2500000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-589424091/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2278579531/10000000000) := imul_px (-589424091/2500000000) (-2278579531/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (458731541/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (59864831/312500000) := imul_nn (458731541/2500000000) (59864831/312500000) hp9 hs9 (by norm_num)
  have hS9 : (149732281/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (807340771/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5738811829/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29248006883/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (168347/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (168347/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5283/2048) (709/65536) (by norm_num) hx10
  have hc10 : (-8519545219/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8403750543/10000000000) := cos_encl2 _ (5283/2048) (isub (-8519545219/10000000000) (-8403750543/10000000000) (imul_py (-2115473869/2500000000) (-4230700143/5000000000) pt49.1 hd10.1 (by norm_num)) (imul_px (-57649743/10000000000) (57649743/10000000000) pt49.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236963521/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355091271/2500000000) := sin_encl2 _ (5283/2048) (iadd (5236963521/10000000000) (1355091271/2500000000) (imul_nn (5328508381/10000000000) (5203926/9765625) pt49.2 hd10.1 (by norm_num)) (imul_nx (-4577243/500000000) (4577243/500000000) pt49.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1209237569/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-234307093/1000000000) := imul_px (-1209237569/5000000000) (-234307093/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (365032759/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (384674823/2500000000) := imul_nn (365032759/2500000000) (384674823/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (158379341/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (286516839/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30154190181/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1231468247/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp51 rp52 h1 h2
  have hx11 : (701275/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (707237/262144) := imul_nn (701275/262144) (707237/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2751/1024) (2981/262144) (by norm_num) hx11
  have hc11 : (-70564743/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8931744291/10000000000) := cos_encl2 _ (2751/1024) (isub (-70564743/78125000) (-8931744291/10000000000) (imul_py (-4491153041/5000000000) (-8981725313/10000000000) pt50.1 hd11.1 (by norm_num)) (imul_px (-24990511/5000000000) (24990511/5000000000) pt50.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (214640869/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2248694087/5000000000) := sin_encl2 _ (2751/1024) (iadd (214640869/500000000) (2248694087/5000000000) (imul_nn (878992137/2000000000) (4395244869/10000000000) pt50.2 hd11.1 (by norm_num)) (imul_nx (-20428661/2000000000) (20428661/2000000000) pt50.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-152112999/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-590511687/2500000000) := imul_px (-152112999/625000000) (-590511687/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1135258131/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (242370047/2000000000) := imul_nn (1135258131/10000000000) (242370047/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (164645683/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (210518127/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3911181039/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3199855641/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1526256421/10000000000) (-1173100491/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (34907290773/10000000000) (17999187981/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-1673242989/625000000) (-6495628557/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (206535829/312500000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (8842761243/10000000000) := iadd (206535829/312500000) (8842761243/10000000000) (iadd (2086314647/625000000) (34825275471/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2938925441/10000000000) (1894663143/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-7249672937/5000000000) (-13933582451/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (12487839441/10000000000) (2666070517/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3542155307/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5800832719/10000000000) := isub (3542155307/10000000000) (5800832719/10000000000) (isub (4218126973/2500000000) (114304201/62500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (206535829/312500000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3542155307/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (35/64) (71/128) (9/8) (4520729/16777216) (206535829/312500000) (3542155307/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (357/320) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (405245/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/524288) := imul_nn (405245/524288) (408835/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (795/1024) (1795/524288) (by norm_num) hx2
  have hc2 : (3555302943/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (715862677/1000000000) := cos_encl2 _ (795/1024) (isub (3555302943/5000000000) (715862677/1000000000) (imul_nn (356729771/500000000) (1783659309/2500000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-11994767/5000000000) (11994767/5000000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3491226913/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3515674239/5000000000) := sin_encl2 _ (795/1024) (iadd (3491226913/5000000000) (3515674239/5000000000) (imul_nn (3503440309/5000000000) (3503460843/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-3053349/1250000000) (3053349/1250000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (601848437/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (974725307/2000000000) := imul_nn (601848437/1250000000) (974725307/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4728012199/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (29918593/62500000) := imul_nn (4728012199/10000000000) (29918593/62500000) hp2 hs2 (by norm_num)
  have hS2 : (1851848437/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2974725307/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4728012199/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (29918593/62500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (1285175/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296329/1048576) := imul_nn (1285175/1048576) (1296329/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2521/2048) (5577/1048576) (by norm_num) hx3
  have hc3 : (3283164089/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3383500423/10000000000) := cos_encl2 _ (2521/2048) (isub (3283164089/10000000000) (3383500423/10000000000) (imul_nn (1666654341/5000000000) (333335583/1000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-50144593/10000000000) (50144593/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1882044037/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9445811389/10000000000) := sin_encl2 _ (2521/2048) (iadd (1882044037/2000000000) (9445811389/10000000000) (imul_nn (9427949111/10000000000) (9428082463/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-8864463/5000000000) (8864463/5000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1769749429/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1839556677/10000000000) := imul_nn (1769749429/10000000000) (1839556677/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5072464047/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2567770539/5000000000) := imul_nn (5072464047/10000000000) (2567770539/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (663381477/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4178295803/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4900238123/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4961257979/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (1621711/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1635633/1048576) := imul_nn (1621711/1048576) (1635633/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3181/2048) (6961/1048576) (by norm_num) hx4
  have hc4 : (3417149/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6052567/250000000) := cos_encl2 _ (3181/2048) (isub (3417149/312500000) (6052567/250000000) (imul_nn (175723787/10000000000) (175727661/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-66375019/10000000000) (66375019/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499853449/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499905611/2500000000) := sin_encl2 _ (3181/2048) (iadd (499853449/500000000) (2499905611/2500000000) (imul_nn (9998235553/10000000000) (9998455871/10000000000) pt43.2 hd4.1 (by norm_num)) (imul_px (-1166573/10000000000) (1166573/10000000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (10027323/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (28053343/2500000000) := imul_nn (10027323/2000000000) (28053343/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (36669399/80000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (463477457/1000000000) := imul_nn (36669399/80000000) (463477457/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (831733677/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2103174573/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14384151121/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (454915329/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (474721/262144) := imul_nn (470687/262144) (474721/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3693/2048) (2017/262144) (by norm_num) hx5
  have hc5 : (-594566587/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1114225591/5000000000) := cos_encl2 _ (3693/2048) (isub (-594566587/2500000000) (-1114225591/5000000000) (imul_py (-2303392857/10000000000) (-2303324673/10000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-74873491/10000000000) (74873491/10000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9713092893/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4874413339/5000000000) := sin_encl2 _ (3693/2048) (iadd (9713092893/10000000000) (4874413339/5000000000) (imul_nn (9730815761/10000000000) (973110381/1000000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-4430717/2500000000) (4430717/2500000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-486990793/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-450611547/5000000000) := imul_px (-486990793/5000000000) (-450611547/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3928137941/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3992478671/10000000000) := imul_nn (3928137941/10000000000) (3992478671/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7830345977/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1592417349/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9156144531/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18549769199/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp35 rp36 h1 h2
  have hx6 : (1048009/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1056823/524288) := imul_nn (1048009/524288) (1056823/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4111/2048) (4407/524288) (by norm_num) hx6
  have hc6 : (-4304129517/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-830326257/2000000000) := cos_encl2 _ (4111/2048) (isub (-4304129517/10000000000) (-830326257/2000000000) (imul_py (-1056988771/2500000000) (-2113902859/5000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-76174433/10000000000) (76174433/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9026392133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4548895003/5000000000) := sin_encl2 _ (4111/2048) (iadd (9026392133/10000000000) (4548895003/5000000000) (imul_nn (4530965497/5000000000) (1812450229/2000000000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-35538861/10000000000) (35538861/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1593142883/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-151533457/1000000000) := imul_px (-1593142883/10000000000) (-151533457/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3294609541/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3367482169/10000000000) := imul_nn (3294609541/10000000000) (3367482169/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14067549071/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (360220973/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21606898603/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2739656421/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7 : (2276359/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2295801/1048576) := imul_nn (2276359/1048576) (2295801/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4465/2048) (9721/1048576) (by norm_num) hx7
  have hc7 : (-5799606999/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2823660731/5000000000) := cos_encl2 _ (4465/2048) (isub (-5799606999/10000000000) (-2823660731/5000000000) (imul_py (-572358721/1000000000) (-5723341251/10000000000) pt46.1 hd7.1 (by norm_num)) (imul_px (-76019789/10000000000) (76019789/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (31822733/39062500) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8253094981/10000000000) := sin_encl2 _ (4465/2048) (iadd (31822733/39062500) (8253094981/10000000000) (imul_nn (65597449/80000000) (256251047/312500000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-53061477/10000000000) (53061477/10000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-985379329/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1890056099/10000000000) := imul_px (-985379329/5000000000) (-1890056099/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1363262943/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2804475957/10000000000) := imul_nn (1363262943/5000000000) (2804475957/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12096790413/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12518782821/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24333424489/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (988869093/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp39 rp40 h1 h2
  have hx8 : (1216247/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1216247/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4771/2048) (5129/524288) (by norm_num) hx8
  have hc8 : (-695145487/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-85114309/125000000) := cos_encl2 _ (4771/2048) (isub (-695145487/1000000000) (-85114309/125000000) (imul_py (-215014513/312500000) (-3440067587/5000000000) pt47.1 hd8.1 (by norm_num)) (imul_px (-35495227/5000000000) (35495227/5000000000) pt47.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (179725229/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3661988349/5000000000) := sin_encl2 _ (4771/2048) (iadd (179725229/250000000) (3661988349/5000000000) (imul_nn (7256319307/10000000000) (7256666551/10000000000) pt47.2 hd8.1 (by norm_num)) (imul_nx (-67310147/10000000000) (67310147/10000000000) pt47.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2193528059/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1056998251/5000000000) := imul_px (-2193528059/10000000000) (-1056998251/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1115965429/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2311077133/10000000000) := imul_nn (1115965429/5000000000) (2311077133/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4951631177/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10404786319/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26565355347/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13516402229/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (160627/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (161997/65536) := imul_nn (160627/65536) (161997/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5041/2048) (685/65536) (by norm_num) hx9
  have hc9 : (-1960103627/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1541703279/2000000000) := cos_encl2 _ (5041/2048) (isub (-1960103627/2500000000) (-1541703279/2000000000) (imul_py (-3887338899/5000000000) (-1554850621/2000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-6573671/1000000000) (6573671/1000000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6207621121/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6370490743/10000000000) := sin_encl2 _ (5041/2048) (iadd (6207621121/10000000000) (6370490743/10000000000) (imul_nn (6288884157/10000000000) (6289227707/10000000000) pt48.2 hd9.1 (by norm_num)) (imul_nx (-20315759/2500000000) (20315759/2500000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-57939249/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2239799443/10000000000) := imul_px (-57939249/250000000) (-2239799443/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1803696797/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (18830711/100000000) := imul_nn (1803696797/10000000000) (18830711/100000000) hp9 hs9 (by norm_num)
  have hS9 : (3792846197/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2041246719/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1773065759/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14457937779/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-3635970719/10000000000) (-1659370211/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (15824611899/5000000000) (32530360003/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-521453241/250000000) (-20158194987/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7155123439/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (4526712297/5000000000) := iadd (7155123439/10000000000) (4526712297/5000000000) (iadd (28013253079/10000000000) (29211619581/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8462788077/10000000000) (2296402559/2500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-2575320167/2000000000) (-12411460313/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (16233271173/10000000000) (169476399/100000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (392660849/1000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (2914469949/5000000000) := isub (392660849/1000000000) (2914469949/5000000000) (isub (2087424839/1000000000) (22062211071/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7155123439/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (392660849/1000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (71/128) (9/16) (9/8) (619903/2097152) (7155123439/10000000000) (392660849/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (177/160) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  rcases le_total t (357/320) with g1 | g1
  · 
    rcases le_total σ (71/128) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (71/128) with g3 | g3
    · 
      exact bx2 σ t h1 g3 g1 h4
    · 
      exact bx3 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (35/64) ≤ s.re → s.re ≤ (9/16) → (177/160) ≤ |s.im| → |s.im| ≤ (9/8) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c56
end EM

#print axioms EM.RB_T120_c56.zeta_ne_zero_rect
