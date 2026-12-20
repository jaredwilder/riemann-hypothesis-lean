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

namespace RB_T120_c61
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

theorem logb38 : (909396539931359/250000000000000) ≤ Real.log (((38:ℕ)):ℝ) ∧ Real.log (((38:ℕ)):ℝ) ≤ (909396539931823/250000000000000) :=
  log_next 37 (by norm_num) 40 (144436716505731/40000000000000) (361091791264513/100000000000000) (909396539931359/250000000000000) (909396539931823/250000000000000) logb37.1 logb37.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb39 : (457945205766087/125000000000000) ≤ Real.log (((39:ℕ)):ℝ) ∧ Real.log (((39:ℕ)):ℝ) ≤ (3663561646130553/1000000000000000) :=
  log_next 38 (by norm_num) 40 (909396539931359/250000000000000) (909396539931823/250000000000000) (457945205766087/125000000000000) (3663561646130553/1000000000000000) logb38.1 logb38.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb40 : (737775890822597/200000000000000) ≤ Real.log (((40:ℕ)):ℝ) ∧ Real.log (((40:ℕ)):ℝ) ≤ (3688879454114843/1000000000000000) :=
  log_next 39 (by norm_num) 40 (457945205766087/125000000000000) (3663561646130553/1000000000000000) (737775890822597/200000000000000) (3688879454114843/1000000000000000) logb39.1 logb39.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb41 : (928393016675839/250000000000000) ≤ Real.log (((41:ℕ)):ℝ) ∧ Real.log (((41:ℕ)):ℝ) ≤ (742714413341043/200000000000000) :=
  log_next 40 (by norm_num) 40 (737775890822597/200000000000000) (3688879454114843/1000000000000000) (928393016675839/250000000000000) (742714413341043/200000000000000) logb40.1 logb40.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb42 : (233604351142651/62500000000000) ≤ Real.log (((42:ℕ)):ℝ) ∧ Real.log (((42:ℕ)):ℝ) ≤ (934417404571069/250000000000000) :=
  log_next 41 (by norm_num) 40 (928393016675839/250000000000000) (742714413341043/200000000000000) (233604351142651/62500000000000) (934417404571069/250000000000000) logb41.1 logb41.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb43 : (376120011569261/100000000000000) ≤ Real.log (((43:ℕ)):ℝ) ∧ Real.log (((43:ℕ)):ℝ) ≤ (3761200115694471/1000000000000000) :=
  log_next 42 (by norm_num) 40 (233604351142651/62500000000000) (934417404571069/250000000000000) (376120011569261/100000000000000) (3761200115694471/1000000000000000) logb42.1 logb42.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb44 : (946047408479327/250000000000000) ≤ Real.log (((44:ℕ)):ℝ) ∧ Real.log (((44:ℕ)):ℝ) ≤ (378418963391917/100000000000000) :=
  log_next 43 (by norm_num) 40 (376120011569261/100000000000000) (3761200115694471/1000000000000000) (946047408479327/250000000000000) (378418963391917/100000000000000) logb43.1 logb43.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb45 : (1903331244884683/500000000000000) ≤ Real.log (((45:ℕ)):ℝ) ∧ Real.log (((45:ℕ)):ℝ) ≤ (3806662489771229/1000000000000000) :=
  log_next 44 (by norm_num) 40 (946047408479327/250000000000000) (378418963391917/100000000000000) (1903331244884683/500000000000000) (3806662489771229/1000000000000000) logb44.1 logb44.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb46 : (3828641396488141/1000000000000000) ≤ Real.log (((46:ℕ)):ℝ) ∧ Real.log (((46:ℕ)):ℝ) ≤ (765728279298001/200000000000000) :=
  log_next 45 (by norm_num) 40 (1903331244884683/500000000000000) (3806662489771229/1000000000000000) (3828641396488141/1000000000000000) (765728279298001/200000000000000) logb45.1 logb45.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb47 : (240634225106819/62500000000000) ≤ Real.log (((47:ℕ)):ℝ) ∧ Real.log (((47:ℕ)):ℝ) ≤ (3850147601710969/1000000000000000) :=
  log_next 46 (by norm_num) 40 (3828641396488141/1000000000000000) (765728279298001/200000000000000) (240634225106819/62500000000000) (3850147601710969/1000000000000000) logb46.1 logb46.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((1420067767/2000000000) ≤ Real.cos (25/32) ∧ Real.cos (25/32) ≤ (1775084709/2500000000)) ∧ ((3520837557/5000000000) ≤ Real.sin (25/32) ∧ Real.sin (25/32) ≤ (1408335023/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3264213701/10000000000) ≤ Real.cos (317/256) ∧ Real.cos (317/256) ≤ (1632106851/5000000000)) ∧ ((9452243591/10000000000) ≤ Real.sin (317/256) ∧ Real.sin (317/256) ≤ (1181530449/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((39039831/5000000000) ≤ Real.cos (3201/2048) ∧ Real.cos (3201/2048) ≤ (78079663/10000000000)) ∧ ((9999695173/10000000000) ≤ Real.sin (3201/2048) ∧ Real.sin (3201/2048) ≤ (4999847587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1206265081/5000000000) ≤ Real.cos (929/512) ∧ Real.cos (929/512) ≤ (-2412530161/10000000000)) ∧ ((4852311259/5000000000) ≤ Real.sin (929/512) ∧ Real.sin (929/512) ≤ (9704622519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5835158631/10000000000) ≤ Real.cos (4493/2048) ∧ Real.cos (4493/2048) ≤ (-583515863/1000000000)) ∧ ((126890897/156250000) ≤ Real.sin (4493/2048) ∧ Real.sin (4493/2048) ≤ (8121017409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6986021261/10000000000) ≤ Real.cos (4801/2048) ∧ Real.cos (4801/2048) ≤ (-349301063/500000000)) ∧ ((7155103559/10000000000) ≤ Real.sin (4801/2048) ∧ Real.sin (4801/2048) ≤ (178877589/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-983999243/1250000000) ≤ Real.cos (5073/2048) ∧ Real.cos (5073/2048) ≤ (-7871993943/10000000000)) ∧ ((1541746399/2500000000) ≤ Real.sin (5073/2048) ∧ Real.sin (5073/2048) ≤ (6166985597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8546658049/10000000000) ≤ Real.cos (1329/512) ∧ Real.cos (1329/512) ≤ (-33385383/39062500)) ∧ ((2595892727/5000000000) ≤ Real.sin (1329/512) ∧ Real.sin (1329/512) ≤ (1038357091/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2263508219/2500000000) ≤ Real.cos (173/64) ∧ Real.cos (173/64) ≤ (-72432263/80000000)) ∧ ((169821029/400000000) ≤ Real.sin (173/64) ∧ Real.sin (173/64) ≤ (2122762863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-589154287/625000000) ≤ Real.cos (5737/2048) ∧ Real.cos (5737/2048) ≤ (-9426468591/10000000000)) ∧ ((1668958499/5000000000) ≤ Real.sin (5737/2048) ∧ Real.sin (5737/2048) ≤ (3337916999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4844573129/5000000000) ≤ Real.cos (2961/1024) ∧ Real.cos (2961/1024) ≤ (-9689146257/10000000000)) ∧ ((309244159/1250000000) ≤ Real.sin (2961/1024) ∧ Real.sin (2961/1024) ≤ (2473953273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-2465429241/2500000000) ≤ Real.cos (6093/2048) ∧ Real.cos (6093/2048) ≤ (-9861716963/10000000000)) ∧ ((1657268397/10000000000) ≤ Real.sin (6093/2048) ∧ Real.sin (6093/2048) ≤ (828634199/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4980273501/5000000000) ≤ Real.cos (1563/512) ∧ Real.cos (1563/512) ≤ (-9960547001/10000000000)) ∧ ((887413903/10000000000) ≤ Real.sin (1563/512) ∧ Real.sin (1563/512) ≤ (55463369/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4999351637/5000000000) ≤ Real.cos (6401/2048) ∧ Real.cos (6401/2048) ≤ (-9998703273/10000000000)) ∧ ((80518381/5000000000) ≤ Real.sin (6401/2048) ∧ Real.sin (6401/2048) ≤ (161036763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-499317509/500000000) ≤ Real.cos (6541/2048) ∧ Real.cos (6541/2048) ≤ (-9986350179/10000000000)) ∧ ((-65289031/1250000000) ≤ Real.sin (6541/2048) ∧ Real.sin (6541/2048) ≤ (-522312247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9931973333/10000000000) ≤ Real.cos (6673/2048) ∧ Real.cos (6673/2048) ≤ (-2482993333/2500000000)) ∧ ((-1164433653/10000000000) ≤ Real.sin (6673/2048) ∧ Real.sin (6673/2048) ≤ (-291108413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-9580903951/10000000000) ≤ Real.cos (7029/2048) ∧ Real.cos (7029/2048) ≤ (-191618079/200000000)) ∧ ((-89520639/312500000) ≤ Real.sin (7029/2048) ∧ Real.sin (7029/2048) ≤ (-2864660447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-9416589131/10000000000) ≤ Real.cos (7137/2048) ∧ Real.cos (7137/2048) ≤ (-941658913/1000000000)) ∧ ((-134627481/400000000) ≤ Real.sin (7137/2048) ∧ Real.sin (7137/2048) ≤ (-210355439/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-9237354889/10000000000) ≤ Real.cos (7239/2048) ∧ Real.cos (7239/2048) ≤ (-1154669361/1250000000)) ∧ ((-3830309997/10000000000) ≤ Real.sin (7239/2048) ∧ Real.sin (7239/2048) ≤ (-957577499/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9043564809/10000000000) ≤ Real.cos (7337/2048) ∧ Real.cos (7337/2048) ≤ (-1130445601/1250000000)) ∧ ((-4267778761/10000000000) ≤ Real.sin (7337/2048) ∧ Real.sin (7337/2048) ≤ (-106694469/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-2208984911/2500000000) ≤ Real.cos (929/256) ∧ Real.cos (929/256) ≤ (-8835939643/10000000000)) ∧ ((-4682538907/10000000000) ≤ Real.sin (929/256) ∧ Real.sin (929/256) ≤ (-2341269453/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-4310849833/5000000000) ≤ Real.cos (3761/1024) ∧ Real.cos (3761/1024) ≤ (-1724339933/2000000000)) ∧ ((-5066191359/10000000000) ≤ Real.sin (3761/1024) ∧ Real.sin (3761/1024) ≤ (-2533095679/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-4199386029/5000000000) ≤ Real.cos (7609/2048) ∧ Real.cos (7609/2048) ≤ (-8398772057/10000000000)) ∧ ((-5427764543/10000000000) ≤ Real.sin (7609/2048) ∧ Real.sin (7609/2048) ≤ (-2713882271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-8169147757/10000000000) ≤ Real.cos (7693/2048) ∧ Real.cos (7693/2048) ≤ (-2042286939/2500000000)) ∧ ((-5767583977/10000000000) ≤ Real.sin (7693/2048) ∧ Real.sin (7693/2048) ≤ (-720947997/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-1983676563/2500000000) ≤ Real.cos (3887/1024) ∧ Real.cos (3887/1024) ≤ (-7934706251/10000000000)) ∧ ((-12172171/20000000) ≤ Real.sin (3887/1024) ∧ Real.sin (3887/1024) ≤ (-6086085499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-7694095903/10000000000) ≤ Real.cos (7853/2048) ∧ Real.cos (7853/2048) ≤ (-3847047951/5000000000)) ∧ ((-6387557299/10000000000) ≤ Real.sin (7853/2048) ∧ Real.sin (7853/2048) ≤ (-3193778649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-7455070133/10000000000) ≤ Real.cos (991/256) ∧ Real.cos (991/256) ≤ (-1863767533/2500000000)) ∧ ((-6664977819/10000000000) ≤ Real.sin (991/256) ∧ Real.sin (991/256) ≤ (-3332488909/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-901179009/1250000000) ≤ Real.cos (4001/1024) ∧ Real.cos (4001/1024) ≤ (-7209432071/10000000000)) ∧ ((-6929941501/10000000000) ≤ Real.sin (4001/1024) ∧ Real.sin (4001/1024) ≤ (-13859883/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-6964901239/10000000000) ≤ Real.cos (8073/2048) ∧ Real.cos (8073/2048) ≤ (-3482450619/5000000000)) ∧ ((-1435132757/2000000000) ≤ Real.sin (8073/2048) ∧ Real.sin (8073/2048) ≤ (-896957973/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-419952261/625000000) ≤ Real.cos (4071/1024) ∧ Real.cos (4071/1024) ≤ (-268769447/400000000)) ∧ ((-7406204509/10000000000) ≤ Real.sin (4071/1024) ∧ Real.sin (4071/1024) ≤ (-1851551127/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-3236695611/5000000000) ≤ Real.cos (8209/2048) ∧ Real.cos (8209/2048) ≤ (-6473391221/10000000000)) ∧ ((-7622021129/10000000000) ≤ Real.sin (8209/2048) ∧ Real.sin (8209/2048) ≤ (-952752641/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-3114130937/5000000000) ≤ Real.cos (4137/1024) ∧ Real.cos (4137/1024) ≤ (-6228261873/10000000000)) ∧ ((-782360237/1000000000) ≤ Real.sin (4137/1024) ∧ Real.sin (4137/1024) ≤ (-7823602369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-1196937151/2000000000) ≤ Real.cos (8337/2048) ∧ Real.cos (8337/2048) ≤ (-2992342877/5000000000)) ∧ ((-1602292563/2000000000) ≤ Real.sin (8337/2048) ∧ Real.sin (8337/2048) ≤ (-4005731407/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (129/256) 129 256 (679881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (172385/1048576) :=
  rpow_hi 37 (by norm_num) (1/2) 128 256 (172385/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-5743443887/10000000000) ≤ Real.cos (4199/1024) ∧ Real.cos (4199/1024) ≤ (-2871721943/5000000000)) ∧ ((-1637227563/2000000000) ≤ Real.sin (4199/1024) ∧ Real.sin (4199/1024) ≤ (-4093068907/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (129/256) 129 256 (1341611/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1360813/8388608) :=
  rpow_hi 38 (by norm_num) (1/2) 128 256 (1360813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-2750592647/5000000000) ≤ Real.cos (4229/1024) ∧ Real.cos (4229/1024) ≤ (-5501185293/10000000000)) ∧ ((-4175432923/5000000000) ≤ Real.sin (4229/1024) ∧ Real.sin (4229/1024) ≤ (-1670173169/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (129/256) 129 256 (1324165/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2686507/16777216) :=
  rpow_hi 39 (by norm_num) (1/2) 128 256 (2686507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-5258359213/10000000000) ≤ Real.cos (8517/2048) ∧ Real.cos (8517/2048) ≤ (-1314589803/2500000000)) ∧ ((-8505860239/10000000000) ≤ Real.sin (8517/2048) ∧ Real.sin (8517/2048) ≤ (-4252930119/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (129/256) 129 256 (1307379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2652713/16777216) :=
  rpow_hi 40 (by norm_num) (1/2) 128 256 (2652713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-5019617919/10000000000) ≤ Real.cos (4287/1024) ∧ Real.cos (4287/1024) ≤ (-2509808959/5000000000)) ∧ ((-4324448981/5000000000) ≤ Real.sin (4287/1024) ∧ Real.sin (4287/1024) ≤ (-8648897961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (129/256) 129 256 (322803/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2620163/16777216) :=
  rpow_hi 41 (by norm_num) (1/2) 128 256 (2620163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-956255533/2000000000) ≤ Real.cos (4315/1024) ∧ Real.cos (4315/1024) ≤ (-149414927/312500000)) ∧ ((-8782902931/10000000000) ≤ Real.sin (4315/1024) ∧ Real.sin (4315/1024) ≤ (-878290293/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (129/256) 129 256 (318907/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2588783/16777216) :=
  rpow_hi 42 (by norm_num) (1/2) 128 256 (2588783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-2274031053/5000000000) ≤ Real.cos (2171/512) ∧ Real.cos (2171/512) ≤ (-909612421/2000000000)) ∧ ((-8905904283/10000000000) ≤ Real.sin (2171/512) ∧ Real.sin (2171/512) ≤ (-4452952141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 43 (by norm_num) (129/256) 129 256 (78787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((43:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (319813/2097152) :=
  rpow_hi 43 (by norm_num) (1/2) 128 256 (319813/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-2158044947/5000000000) ≤ Real.cos (8737/2048) ∧ Real.cos (8737/2048) ≤ (-4316089893/10000000000)) ∧ ((-2255151991/2500000000) ≤ Real.sin (8737/2048) ∧ Real.sin (8737/2048) ≤ (-9020607963/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 44 (by norm_num) (129/256) 129 256 (2492145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((44:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2529263/16777216) :=
  rpow_hi 44 (by norm_num) (1/2) 128 256 (2529263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-4085684447/10000000000) ≤ Real.cos (8789/2048) ∧ Real.cos (8789/2048) ≤ (-2042842223/5000000000)) ∧ ((-1825455369/2000000000) ≤ Real.sin (8789/2048) ∧ Real.sin (8789/2048) ≤ (-2281819211/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 45 (by norm_num) (129/256) 129 256 (2464083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((45:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1250501/8388608) :=
  rpow_hi 45 (by norm_num) (1/2) 128 256 (1250501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-3857150597/10000000000) ≤ Real.cos (1105/256) ∧ Real.cos (1105/256) ≤ (-964287649/2500000000)) ∧ ((-9226179561/10000000000) ≤ Real.sin (1105/256) ∧ Real.sin (1105/256) ≤ (-230654489/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 46 (by norm_num) (129/256) 129 256 (2436943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((46:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (618417/4194304) :=
  rpow_hi 46 (by norm_num) (1/2) 128 256 (618417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 130 256 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((29:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3074743/16777216) :=
  rpow_hi 29 (by norm_num) (129/256) 129 256 (3074743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (65/128) 130 256 (745691/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((30:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1511331/8388608) :=
  rpow_hi 30 (by norm_num) (129/256) 129 256 (1511331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (65/128) 130 256 (2933509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((31:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2973129/16777216) :=
  rpow_hi 31 (by norm_num) (129/256) 129 256 (2973129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (65/128) 130 256 (2886593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((32:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1462971/8388608) :=
  rpow_hi 32 (by norm_num) (129/256) 129 256 (1462971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (65/128) 130 256 (2841837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((33:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2880923/16777216) :=
  rpow_hi 33 (by norm_num) (129/256) 129 256 (2880923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt199 : ((3538114591/5000000000) ≤ Real.cos (1607/2048) ∧ Real.cos (1607/2048) ≤ (7076229183/10000000000)) ∧ ((7065902671/10000000000) ≤ Real.sin (1607/2048) ∧ Real.sin (1607/2048) ≤ (441618917/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((128535919/400000000) ≤ Real.cos (2547/2048) ∧ Real.cos (2547/2048) ≤ (401674747/1250000000)) ∧ ((9469639563/10000000000) ≤ Real.sin (2547/2048) ∧ Real.sin (2547/2048) ≤ (2367409891/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((14603887/10000000000) ≤ Real.cos (1607/1024) ∧ Real.cos (1607/1024) ≤ (912743/625000000)) ∧ ((1249998667/1250000000) ≤ Real.sin (1607/1024) ∧ Real.sin (1607/1024) ≤ (9999989337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-620885899/2500000000) ≤ Real.cos (3731/2048) ∧ Real.cos (3731/2048) ≤ (-496708719/2000000000)) ∧ ((15135457/15625000) ≤ Real.sin (3731/2048) ∧ Real.sin (3731/2048) ≤ (9686692481/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-552160137/1250000000) ≤ Real.cos (2077/1024) ∧ Real.cos (2077/1024) ≤ (-883456219/2000000000)) ∧ ((1794297943/2000000000) ≤ Real.sin (2077/1024) ∧ Real.sin (2077/1024) ≤ (2242872429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-5906308467/10000000000) ≤ Real.cos (4511/2048) ∧ Real.cos (4511/2048) ≤ (-2953154233/5000000000)) ∧ ((504338677/625000000) ≤ Real.sin (4511/2048) ∧ Real.sin (4511/2048) ≤ (8069418833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((-7055561091/10000000000) ≤ Real.cos (4821/2048) ∧ Real.cos (4821/2048) ≤ (-705556109/1000000000)) ∧ ((7086540601/10000000000) ≤ Real.sin (4821/2048) ∧ Real.sin (4821/2048) ≤ (3543270301/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-7934814691/10000000000) ≤ Real.cos (2547/1024) ∧ Real.cos (2547/1024) ≤ (-793481469/1000000000)) ∧ ((6085944119/10000000000) ≤ Real.sin (2547/1024) ∧ Real.sin (2547/1024) ≤ (152148603/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-1720386999/2000000000) ≤ Real.cos (2669/1024) ∧ Real.cos (2669/1024) ≤ (-4300967497/5000000000)) ∧ ((1274919467/2500000000) ≤ Real.sin (2669/1024) ∧ Real.sin (2669/1024) ≤ (5099677869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-9101140161/10000000000) ≤ Real.cos (5559/2048) ∧ Real.cos (5559/2048) ≤ (-28441063/31250000)) ∧ ((2071789551/5000000000) ≤ Real.sin (5559/2048) ∧ Real.sin (5559/2048) ≤ (4143579103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((-1892987331/2000000000) ≤ Real.cos (5761/2048) ∧ Real.cos (5761/2048) ≤ (-4732468327/5000000000)) ∧ ((3227223903/10000000000) ≤ Real.sin (5761/2048) ∧ Real.sin (5761/2048) ≤ (100850747/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((-2429655811/2500000000) ≤ Real.cos (5947/2048) ∧ Real.cos (5947/2048) ≤ (-9718623243/10000000000)) ∧ ((2355496177/10000000000) ≤ Real.sin (5947/2048) ∧ Real.sin (5947/2048) ≤ (1177748089/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((-4940606021/5000000000) ≤ Real.cos (3059/1024) ∧ Real.cos (3059/1024) ≤ (-9881212041/10000000000)) ∧ ((98353/640000) ≤ Real.sin (3059/1024) ∧ Real.sin (3059/1024) ≤ (768382813/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-9971010031/10000000000) ≤ Real.cos (3139/1024) ∧ Real.cos (3139/1024) ≤ (-997101003/1000000000)) ∧ ((760893531/10000000000) ≤ Real.sin (3139/1024) ∧ Real.sin (3139/1024) ≤ (190223383/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-4999978673/5000000000) ≤ Real.cos (1607/512) ∧ Real.cos (1607/512) ≤ (-1999991469/2000000000)) ∧ ((456371/156250000) ≤ Real.sin (1607/512) ∧ Real.sin (1607/512) ≤ (5841549/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-1995655221/2000000000) ≤ Real.cos (6569/2048) ∧ Real.cos (6569/2048) ≤ (-1247284513/1250000000)) ∧ ((-41174457/625000000) ≤ Real.sin (6569/2048) ∧ Real.sin (6569/2048) ≤ (-658791311/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((-9915125609/10000000000) ≤ Real.cos (6701/2048) ∧ Real.cos (6701/2048) ≤ (-1239390701/1250000000)) ∧ ((-260021859/2000000000) ≤ Real.sin (6701/2048) ∧ Real.sin (6701/2048) ≤ (-650054647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((-4908679933/5000000000) ≤ Real.cos (3413/1024) ∧ Real.cos (3413/1024) ≤ (-1963471973/2000000000)) ∧ ((-76099359/400000000) ≤ Real.sin (3413/1024) ∧ Real.sin (3413/1024) ≤ (-951241987/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-38157523/40000000) ≤ Real.cos (3529/1024) ∧ Real.cos (3529/1024) ≤ (-9539380749/10000000000)) ∧ ((-150001791/500000000) ≤ Real.sin (3529/1024) ∧ Real.sin (3529/1024) ≤ (-3000035819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-374719521/400000000) ≤ Real.cos (3583/1024) ∧ Real.cos (3583/1024) ≤ (-1170998503/1250000000)) ∧ ((-3498685521/10000000000) ≤ Real.sin (3583/1024) ∧ Real.sin (3583/1024) ≤ (-43733569/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((-2295064449/2500000000) ≤ Real.cos (7269/2048) ∧ Real.cos (7269/2048) ≤ (-1836051559/2000000000)) ∧ ((-3965207033/10000000000) ≤ Real.sin (7269/2048) ∧ Real.sin (7269/2048) ≤ (-495650879/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((-8977931097/10000000000) ≤ Real.cos (921/256) ∧ Real.cos (921/256) ≤ (-1122241387/1250000000)) ∧ ((-4404174523/10000000000) ≤ Real.sin (921/256) ∧ Real.sin (921/256) ≤ (-2202087261/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-8764051849/10000000000) ≤ Real.cos (7463/2048) ∧ Real.cos (7463/2048) ≤ (-1095506481/1250000000)) ∧ ((-4815744511/10000000000) ≤ Real.sin (7463/2048) ∧ Real.sin (7463/2048) ≤ (-481574451/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-1708298243/2000000000) ≤ Real.cos (3777/1024) ∧ Real.cos (3777/1024) ≤ (-4270745607/5000000000)) ∧ ((-1300070379/2500000000) ≤ Real.sin (3777/1024) ∧ Real.sin (3777/1024) ≤ (-1040056303/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-2078235367/2500000000) ≤ Real.cos (7641/2048) ∧ Real.cos (7641/2048) ≤ (-8312941467/10000000000)) ∧ ((-2779163731/5000000000) ≤ Real.sin (7641/2048) ∧ Real.sin (7641/2048) ≤ (-5558327461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-1615607147/2000000000) ≤ Real.cos (7725/2048) ∧ Real.cos (7725/2048) ≤ (-4039017867/5000000000)) ∧ ((-5894517681/10000000000) ≤ Real.sin (7725/2048) ∧ Real.sin (7725/2048) ≤ (-73681471/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-1567122727/2000000000) ≤ Real.cos (7807/2048) ∧ Real.cos (7807/2048) ≤ (-3917806817/5000000000)) ∧ ((-6213144049/10000000000) ≤ Real.sin (7807/2048) ∧ Real.sin (7807/2048) ≤ (-388321503/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-379667759/500000000) ≤ Real.cos (7885/2048) ∧ Real.cos (7885/2048) ≤ (-7593355179/10000000000)) ∧ ((-6506992941/10000000000) ≤ Real.sin (7885/2048) ∧ Real.sin (7885/2048) ≤ (-325349647/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((-734671233/1000000000) ≤ Real.cos (7961/2048) ∧ Real.cos (7961/2048) ≤ (-7346712329/10000000000)) ∧ ((-6784233041/10000000000) ≤ Real.sin (7961/2048) ∧ Real.sin (7961/2048) ≤ (-84802913/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-7096836907/10000000000) ≤ Real.cos (8035/2048) ∧ Real.cos (8035/2048) ≤ (-3548418453/5000000000)) ∧ ((-7045204463/10000000000) ≤ Real.sin (8035/2048) ∧ Real.sin (8035/2048) ≤ (-3522602231/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-6848378597/10000000000) ≤ Real.cos (4053/1024) ∧ Real.cos (4053/1024) ≤ (-1712094649/2500000000)) ∧ ((-910869353/1250000000) ≤ Real.sin (4053/1024) ∧ Real.sin (4053/1024) ≤ (-7286954823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-6595361327/10000000000) ≤ Real.cos (511/128) ∧ Real.cos (511/128) ≤ (-3297680663/5000000000)) ∧ ((-7516728609/10000000000) ≤ Real.sin (511/128) ∧ Real.sin (511/128) ≤ (-234897769/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-6345967523/10000000000) ≤ Real.cos (8243/2048) ∧ Real.cos (8243/2048) ≤ (-3172983761/5000000000)) ∧ ((-3864217133/5000000000) ≤ Real.sin (8243/2048) ∧ Real.sin (8243/2048) ≤ (-1545686853/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-762190693/1250000000) ≤ Real.cos (2077/512) ∧ Real.cos (2077/512) ≤ (-6097525543/10000000000)) ∧ ((-1585183677/2000000000) ≤ Real.sin (2077/512) ∧ Real.sin (2077/512) ≤ (-495369899/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-5846903841/10000000000) ≤ Real.cos (2093/512) ∧ Real.cos (2093/512) ≤ (-36543149/62500000)) ∧ ((-2028141321/2500000000) ≤ Real.sin (2093/512) ∧ Real.sin (2093/512) ≤ (-8112565283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-2801356089/5000000000) ≤ Real.cos (8433/2048) ∧ Real.cos (8433/2048) ≤ (-5602712177/10000000000)) ∧ ((-258846631/312500000) ≤ Real.sin (8433/2048) ∧ Real.sin (8433/2048) ≤ (-8283092191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-1070710081/2000000000) ≤ Real.cos (4247/1024) ∧ Real.cos (4247/1024) ≤ (-1338387601/2500000000)) ∧ ((-8446271253/10000000000) ≤ Real.sin (4247/1024) ∧ Real.sin (4247/1024) ≤ (-2111567813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-25561173/50000000) ≤ Real.cos (1069/256) ∧ Real.cos (1069/256) ≤ (-5112234599/10000000000)) ∧ ((-8594478309/10000000000) ≤ Real.sin (1069/256) ∧ Real.sin (1069/256) ≤ (-2148619577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-4866818851/10000000000) ≤ Real.cos (4305/1024) ∧ Real.cos (4305/1024) ≤ (-97336377/200000000)) ∧ ((-8735792711/10000000000) ≤ Real.sin (4305/1024) ∧ Real.sin (4305/1024) ≤ (-873579271/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-4630488333/10000000000) ≤ Real.cos (8665/2048) ∧ Real.cos (8665/2048) ≤ (-1157622083/2500000000)) ∧ ((-4431663847/5000000000) ≤ Real.sin (8665/2048) ∧ Real.sin (8665/2048) ≤ (-8863327693/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-4390818433/10000000000) ≤ Real.cos (545/128) ∧ Real.cos (545/128) ≤ (-34303269/78125000)) ∧ ((-4492235343/5000000000) ≤ Real.sin (545/128) ∧ Real.sin (545/128) ≤ (-1796894137/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-4156865887/10000000000) ≤ Real.cos (8773/2048) ∧ Real.cos (8773/2048) ≤ (-2078432943/5000000000)) ∧ ((-9095079219/10000000000) ≤ Real.sin (8773/2048) ∧ Real.sin (8773/2048) ≤ (-4547539609/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-3924621093/10000000000) ≤ Real.cos (8825/2048) ∧ Real.cos (8825/2048) ≤ (-981155273/2500000000)) ∧ ((-4598840867/5000000000) ≤ Real.sin (8825/2048) ∧ Real.sin (8825/2048) ≤ (-9197681733/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-738876823/2000000000) ≤ Real.cos (2219/512) ∧ Real.cos (2219/512) ≤ (-1847192057/5000000000)) ∧ ((-464627609/500000000) ≤ Real.sin (2219/512) ∧ Real.sin (2219/512) ≤ (-9292552179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-433304593/1250000000) ≤ Real.cos (4463/1024) ∧ Real.cos (4463/1024) ≤ (-3466436743/10000000000)) ∧ ((-4689984443/5000000000) ≤ Real.sin (4463/1024) ∧ Real.sin (4463/1024) ≤ (-1875993777/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp245 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 47 (by norm_num) (129/256) 129 256 (602669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((47:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2447211/16777216) :=
  rpow_hi 47 (by norm_num) (1/2) 128 256 (2447211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (65/128) 130 256 (349885/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((34:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2837909/16777216) :=
  rpow_hi 34 (by norm_num) (129/256) 129 256 (2837909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (65/128) 130 256 (2758179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((35:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2796757/16777216) :=
  rpow_hi 35 (by norm_num) (129/256) 129 256 (2796757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨46, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (624778003/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1257402989/2500000000) := imul_nn (624778003/1250000000) (1257402989/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (991356139/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (997640937/2000000000) := imul_nn (991356139/2000000000) (997640937/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1874778003/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3757402989/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (991356139/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (997640937/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1861260127/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1899917099/10000000000) := imul_nn (1861260127/10000000000) (1899917099/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1085718889/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5462548197/10000000000) := imul_nn (1085718889/2000000000) (5462548197/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16859484151/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3385905811/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (519268757/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5225376441/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (21883897/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (28038359/5000000000) := imul_nn (21883897/10000000000) (28038359/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (19890731/40000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4999981807/10000000000) := imul_nn (19890731/40000000) (4999981807/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1055085503/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16985605773/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1535805789/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15450734689/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1095563707/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1055603627/10000000000) := imul_px (-1095563707/10000000000) (-1055603627/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4308693743/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4344179191/10000000000) := imul_nn (4308693743/10000000000) (4344179191/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15785804341/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7965001073/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19666751633/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (494872847/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-27947847/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-436208223/2500000000) := imul_px (-27947847/156250000) (-436208223/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3644200741/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3685046089/10000000000) := imul_nn (3644200741/10000000000) (3685046089/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13997142133/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7092584627/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11655476187/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23479959969/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2219906113/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2174443407/10000000000) := imul_px (-2219906113/10000000000) (-2174443407/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (11858959/39062500) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3079820249/10000000000) := imul_nn (11858959/39062500) (3079820249/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (588861801/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12010725847/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13173422939/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13279890109/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-620569947/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-38088633/156250000) := imul_px (-620569947/2500000000) (-38088633/156250000) hp8 hc8 (by norm_num)
  have hi8 : (249725721/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1270883827/5000000000) := imul_nn (249725721/1000000000) (1270883827/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1161869529/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1914610667/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1802756443/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (909423371/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2634634581/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1295496161/5000000000) := imul_px (-2634634581/10000000000) (-1295496161/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2024605857/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2069238587/10000000000) := imul_nn (2024605857/10000000000) (2069238587/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6660321651/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6982061013/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6173741789/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31170786459/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-16948249/62500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-533900323/2000000000) := imul_px (-16948249/62500000) (-533900323/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (806165993/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (828324637/5000000000) := imul_nn (806165993/5000000000) (828324637/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3948601811/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2156279699/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32481040931/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32827435733/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1368626169/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-84284621/312500000) := imul_px (-1368626169/5000000000) (-84284621/312500000) hp11 hc11 (by norm_num)
  have hi11 : (313143479/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (323941391/2500000000) := imul_nn (313143479/2500000000) (323941391/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1211349473/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (807725763/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33733614847/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34123201297/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2931159/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2943529/1048576) := imul_nn (2931159/1048576) (2943529/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5737/2048) (6185/1048576) (by norm_num) hx12
  have hc12 : (-1889231443/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1881323197/2000000000) := cos_encl2 _ (5737/2048) (isub (-1889231443/2000000000) (-1881323197/2000000000) (imul_py (-589154287/625000000) (-294572019/312500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19688623/10000000000) (19688623/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (656451427/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (678703759/2000000000) := sin_encl2 _ (5737/2048) (iadd (656451427/2000000000) (678703759/2000000000) (imul_nn (3337858931/10000000000) (3337916999/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-13900449/2500000000) (13900449/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1363436173/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-537844841/2000000000) := imul_px (-1363436173/5000000000) (-537844841/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (469176447/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (195925017/2000000000) := imul_nn (469176447/5000000000) (195925017/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1515522873/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1073772679/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34671967741/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17551413191/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3025737/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3038391/1048576) := imul_nn (3025737/1048576) (3038391/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2961/1024) (6327/1048576) (by norm_num) hx13
  have hc13 : (-9704073839/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1934808459/2000000000) := cos_encl2 _ (2961/1024) (isub (-9704073839/10000000000) (-1934808459/2000000000) (imul_py (-4844573129/5000000000) (-2422242469/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-14927581/10000000000) (14927581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2415444921/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (633104147/2500000000) := sin_encl2 _ (2961/1024) (iadd (2415444921/10000000000) (633104147/2500000000) (imul_nn (618477059/2500000000) (2473953273/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11692663/2000000000) (11692663/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-672856819/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-265634641/1000000000) := imul_px (-672856819/2500000000) (-265634641/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (33162241/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (351183183/5000000000) := imul_nn (33162241/500000000) (351183183/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4206950149/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3730119089/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35335212561/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8951298187/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3113101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3126131/1048576) := imul_nn (3113101/1048576) (3126131/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6093/2048) (6515/1048576) (by norm_num) hx14
  have hc14 : (-1974402777/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2462807423/2500000000) := cos_encl2 _ (6093/2048) (isub (-1974402777/2000000000) (-2462807423/2500000000) (imul_py (-2465429241/2500000000) (-9861526613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10296921/10000000000) (10296921/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (199495463/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (859270551/5000000000) := sin_encl2 _ (6093/2048) (iadd (199495463/1250000000) (859270551/5000000000) (imul_nn (207154551/1250000000) (828634199/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-478693/78125000) (478693/78125000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2638408113/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-651462087/2500000000) := imul_px (-2638408113/10000000000) (-651462087/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (105541123/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (459299677/10000000000) := imul_nn (105541123/2500000000) (459299677/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3422679131/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6335967437/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35757377053/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1450579697/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3194191/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3207857/1048576) := imul_nn (3194191/1048576) (3207857/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1563/512) (6833/1048576) (by norm_num) hx15
  have hc15 : (-9966329797/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4977276361/5000000000) := cos_encl2 _ (1563/512) (isub (-9966329797/10000000000) (-4977276361/5000000000) (imul_py (-4980273501/5000000000) (-9960335517/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1156559/2000000000) (1156559/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (205621897/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (952321377/10000000000) := sin_encl2 _ (1563/512) (iadd (205621897/2500000000) (952321377/10000000000) (imul_nn (887395061/10000000000) (55463369/625000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64907473/10000000000) (64907473/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-643324187/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2543207437/10000000000) := imul_px (-643324187/2500000000) (-2543207437/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (210130641/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (122944231/5000000000) := imul_nn (210130641/10000000000) (122944231/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-941865501/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4439587437/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (17983753847/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (36510380887/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3270317/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3284307/1048576) := imul_nn (3270317/1048576) (3284307/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6401/2048) (6995/1048576) (by norm_num) hx16
  have hc16 : (-9999777543/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2499351631/2500000000) := cos_encl2 _ (6401/2048) (isub (-9999777543/10000000000) (-2499351631/2500000000) (imul_py (-4999351637/5000000000) (-9998480793/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1074269/10000000000) (1074269/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (94332309/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7116801/312500000) := sin_encl2 _ (6401/2048) (iadd (94332309/10000000000) (7116801/312500000) (imul_nn (80516589/5000000000) (161036763/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66700869/10000000000) (66700869/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1249972789/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-309053431/1250000000) := imul_px (-1249972789/5000000000) (-309053431/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (23329029/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (14233609/2500000000) := imul_nn (23329029/10000000000) (14233609/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-2979650147/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5675801161/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35990836723/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (36567315323/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3341863/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3356121/1048576) := imul_nn (3341863/1048576) (3356121/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6541/2048) (7129/1048576) (by norm_num) hx17
  have hc17 : (-156092207/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9982568311/10000000000) := cos_encl2 _ (6541/2048) (isub (-156092207/156250000) (-9982568311/10000000000) (imul_py (-499317509/500000000) (-9986119379/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-887767/2500000000) (887767/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-590206889/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-227202767/5000000000) := sin_encl2 _ (6541/2048) (iadd (-590206889/10000000000) (-227202767/5000000000) (imul_py (-65289031/1250000000) (-20892007/400000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-67894641/10000000000) (67894641/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2422908391/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-598619877/2500000000) := imul_px (-2422908391/10000000000) (-598619877/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-143146283/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-108996473/10000000000) := imul_px (-143146283/10000000000) (-108996473/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14341508979/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1374608183/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (896192261/250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (729166377/200000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3409323/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3423829/1048576) := imul_nn (3409323/1048576) (3423829/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6673/2048) (7253/1048576) (by norm_num) hx18
  have hc18 : (-9940027721/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4961840673/5000000000) := cos_encl2 _ (6673/2048) (isub (-9940027721/10000000000) (-4961840673/5000000000) (imul_py (-9931973333/10000000000) (-4965867867/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2013597/2500000000) (2013597/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1233133111/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1095706337/10000000000) := sin_encl2 _ (6673/2048) (iadd (-1233133111/10000000000) (-1095706337/10000000000) (imul_py (-1164433653/10000000000) (-232881159/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34349729/5000000000) (34349729/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-468577669/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-72274137/312500000) := imul_px (-468577669/2000000000) (-72274137/312500000) hp18 hc18 (by norm_num)
  have hi18 : (-290652429/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-51072163/2000000000) := imul_px (-290652429/10000000000) (-51072163/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4171099331/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8029427107/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (35557038011/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7240591607/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3473277/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3487875/1048576) := imul_nn (3473277/1048576) (3487875/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3399/1024) (7299/1048576) (by norm_num) hx19
  have hc19 : (-1231844937/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-393196247/400000000) := cos_encl2 _ (3399/1024) (isub (-1231844937/1250000000) (-393196247/400000000) (imul_py (-4921226031/5000000000) (-9842213609/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-6153717/5000000000) (6153717/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-918300327/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1699533781/10000000000) := sin_encl2 _ (3399/1024) (iadd (-918300327/5000000000) (-1699533781/10000000000) (imul_py (-442022159/2500000000) (-1768045799/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-34256009/5000000000) (34256009/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-282604807/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2229344449/10000000000) := imul_px (-282604807/1250000000) (-2229344449/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-421345381/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-48180091/1250000000) := imul_px (-421345381/10000000000) (-48180091/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-947261789/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18288198663/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3513569263/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (35817517307/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3533909/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3549099/1048576) := imul_nn (3533909/1048576) (3549099/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6917/2048) (7595/1048576) (by norm_num) hx20
  have hc20 : (-9740088613/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9705983631/10000000000) := cos_encl2 _ (6917/2048) (isub (-9740088613/10000000000) (-9705983631/10000000000) (imul_py (-194463273/200000000) (-4861454297/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-16924963/10000000000) (16924963/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2407109653/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-566548891/2500000000) := sin_encl2 _ (6917/2048) (iadd (-2407109653/10000000000) (-566548891/2500000000) (imul_py (-2336683257/10000000000) (-58415549/250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-17606599/2500000000) (17606599/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-43559029/200000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-429014689/2000000000) := imul_px (-43559029/200000000) (-429014689/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-269123217/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-500841141/10000000000) := imul_px (-269123217/5000000000) (-500841141/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2112318723/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5108318027/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (8649361549/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (17658338083/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1795633/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1803215/524288) := imul_nn (1795633/524288) (1803215/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7029/2048) (3791/524288) (by norm_num) hx21
  have hc21 : (-480080881/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9559939817/10000000000) := cos_encl2 _ (7029/2048) (isub (-480080881/500000000) (-9559939817/10000000000) (imul_py (-9580903951/10000000000) (-4790326743/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-20713669/10000000000) (20713669/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2933937653/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1397654177/5000000000) := sin_encl2 _ (7029/2048) (iadd (-2933937653/10000000000) (-1397654177/5000000000) (imul_py (-89520639/312500000) (-2864585559/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-13855441/2000000000) (13855441/2000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-523811517/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-2061485559/10000000000) := imul_px (-523811517/2500000000) (-2061485559/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-640238091/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-120554897/2000000000) := imul_px (-640238091/10000000000) (-120554897/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-11609216649/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22494757667/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6791441621/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (34713901681/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1823171/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1830973/524288) := imul_nn (1823171/524288) (1830973/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7137/2048) (3901/524288) (by norm_num) hx22
  have hc22 : (-9441631751/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9391285849/10000000000) := cos_encl2 _ (7137/2048) (isub (-9441631751/10000000000) (-9391285849/10000000000) (imul_py (-9416589131/10000000000) (-9416328469/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-1252131/500000000) (1252131/500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-858937947/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-659105819/2000000000) := sin_encl2 _ (7137/2048) (iadd (-858937947/2500000000) (-659105819/2000000000) (imul_py (-134627481/400000000) (-1682796929/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-70064763/10000000000) (70064763/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-2012964077/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-247274671/1250000000) := imul_px (-2012964077/10000000000) (-247274671/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-732505261/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-86772023/1250000000) := imul_px (-732505261/10000000000) (-86772023/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-201851179/80000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-4894591007/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (8306175711/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (34019725497/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (231159/65536) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (232137/65536) := imul_nn (231159/65536) (232137/65536) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7239/2048) (489/65536) (by norm_num) hx23
  have hc23 : (-9265934931/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4604258851/5000000000) := cos_encl2 _ (7239/2048) (isub (-9265934931/10000000000) (-4604258851/5000000000) (imul_py (-9237354889/10000000000) (-577318609/625000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-14290021/5000000000) (14290021/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-3899234963/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-940319601/2500000000) := sin_encl2 _ (7239/2048) (iadd (-3899234963/10000000000) (-940319601/2500000000) (imul_py (-3830309997/10000000000) (-383020337/1000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-34462483/5000000000) (34462483/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1932082449/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1896733179/10000000000) := imul_px (-1932082449/10000000000) (-1896733179/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-813047307/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-774732891/10000000000) := imul_px (-813047307/10000000000) (-774732891/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1697717489/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13184844107/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (32411655537/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (16622496303/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1874241/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1882303/524288) := imul_nn (1874241/524288) (1882303/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7337/2048) (4031/524288) (by norm_num) hx24
  have hc24 : (-4538188861/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-9010484597/10000000000) := cos_encl2 _ (7337/2048) (isub (-4538188861/5000000000) (-9010484597/10000000000) (imul_py (-9043564809/10000000000) (-904329751/1000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-32812913/10000000000) (32812913/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1084327603/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4198120967/10000000000) := sin_encl2 _ (7337/2048) (iadd (-1084327603/2500000000) (-4198120967/10000000000) (imul_py (-4267778761/10000000000) (-2133826309/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-69531651/10000000000) (69531651/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-926354497/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-363312863/2000000000) := imul_px (-926354497/5000000000) (-363312863/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-88535033/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-846364771/10000000000) := imul_px (-88535033/1000000000) (-846364771/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14508094409/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28186252529/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (31526305207/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (6479725567/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (949285/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (953307/262144) := imul_nn (949285/262144) (953307/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (929/256) (2011/262144) (by norm_num) hx25
  have hc25 : (-2217965267/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4399879111/5000000000) := cos_encl2 _ (929/256) (isub (-2217965267/2500000000) (-4399879111/5000000000) (imul_py (-2208984911/2500000000) (-4417839823/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-2245089/625000000) (2245089/625000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1187580637/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4614617481/10000000000) := sin_encl2 _ (929/256) (iadd (-1187580637/2500000000) (-4614617481/10000000000) (imul_py (-4682538907/10000000000) (-2341200561/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-67783641/10000000000) (67783641/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-354874739/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-434489877/2500000000) := imul_px (-354874739/2000000000) (-434489877/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (-950065303/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-911390759/10000000000) := imul_px (-950065303/10000000000) (-911390759/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30790562513/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29924212037/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (955507497/312500000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (7871809269/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1921553/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1929711/524288) := imul_nn (1921553/524288) (1929711/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3761/1024) (4079/524288) (by norm_num) hx26
  have hc26 : (-1082639377/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8582023381/10000000000) := cos_encl2 _ (3761/1024) (isub (-1082639377/1250000000) (-8582023381/10000000000) (imul_py (-4310849833/5000000000) (-8621438731/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-788307/200000000) (788307/200000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-513326883/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4998960559/10000000000) := sin_encl2 _ (3761/1024) (iadd (-513326883/1000000000) (-4998960559/10000000000) (imul_py (-5066191359/10000000000) (-506603803/1000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-67077471/10000000000) (67077471/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-42464639/250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-830893573/5000000000) := imul_px (-42464639/250000000) (-830893573/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1006717529/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-967977833/10000000000) := imul_px (-1006717529/10000000000) (-967977833/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32489148073/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31585999183/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (236556179/80000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (30519259243/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (30371/8192) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (30501/8192) := imul_nn (30371/8192) (30501/8192) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7609/2048) (65/8192) (by norm_num) hx27
  have hc27 : (-4220919519/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4177720347/5000000000) := cos_encl2 _ (7609/2048) (isub (-4220919519/5000000000) (-4177720347/5000000000) (imul_py (-4199386029/5000000000) (-4199253837/5000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-2153349/500000000) (2153349/500000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-5494405191/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1072190607/2000000000) := sin_encl2 _ (7609/2048) (iadd (-5494405191/10000000000) (-1072190607/2000000000) (imul_py (-5427764543/10000000000) (-5427593683/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-8330081/1250000000) (8330081/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-812316913/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-317486921/2000000000) := imul_px (-812316913/5000000000) (-317486921/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-528699759/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-40740699/400000000) := imul_px (-528699759/5000000000) (-40740699/400000000) hp27 hs27 (by norm_num)
  have hS27 : (-34113781899/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8293358447/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (28512122857/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3687592721/1250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (3930425/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (3947207/1048576) := imul_nn (3930425/1048576) (3947207/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7693/2048) (8391/1048576) (by norm_num) hx28
  have hc28 : (-4107650793/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1624546473/2000000000) := cos_encl2 _ (7693/2048) (isub (-4107650793/5000000000) (-1624546473/2000000000) (imul_py (-8169147757/10000000000) (-4084443097/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-46153829/10000000000) (46153829/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1166591159/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-570202749/1000000000) := sin_encl2 _ (7693/2048) (iadd (-1166591159/2000000000) (-570202749/1000000000) (imul_py (-5767583977/10000000000) (-1441849827/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-32685909/5000000000) (32685909/5000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-194068393/1250000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-378799887/2500000000) := imul_px (-194068393/1250000000) (-378799887/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (-275581449/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-212729143/2000000000) := imul_px (-275581449/2500000000) (-212729143/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35666329043/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-4336079167/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (27409797061/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (28437096053/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (3971801/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3988775/1048576) := imul_nn (3971801/1048576) (3988775/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (3887/1024) (8487/1048576) (by norm_num) hx29
  have hc29 : (-3991983009/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7885186583/10000000000) := cos_encl2 _ (3887/1024) (isub (-3991983009/5000000000) (-7885186583/10000000000) (imul_py (-1983676563/2500000000) (-7934446349/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-24629883/5000000000) (24629883/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1230061539/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6021663953/10000000000) := sin_encl2 _ (3887/1024) (iadd (-1230061539/2000000000) (-6021663953/10000000000) (imul_py (-12172171/20000000) (-1521471537/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-12844439/2000000000) (12844439/2000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-741293159/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-361276907/2500000000) := imul_px (-741293159/5000000000) (-361276907/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-45683371/400000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1103582321/10000000000) := imul_px (-45683371/400000000) (-1103582321/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-37148915361/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-9033435241/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (13133856393/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (6833378433/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4012215/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4029257/1048576) := imul_nn (4012215/1048576) (4029257/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7853/2048) (8521/1048576) (by norm_num) hx30
  have hc30 : (-242062589/312500000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7641934913/10000000000) := cos_encl2 _ (7853/2048) (isub (-242062589/312500000) (-7641934913/10000000000) (imul_py (-7694095903/10000000000) (-3846920929/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-10381389/2000000000) (10381389/2000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3225040757/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3162411089/5000000000) := sin_encl2 _ (7853/2048) (iadd (-3225040757/5000000000) (-3162411089/5000000000) (imul_py (-6387557299/10000000000) (-6387346393/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-12504843/2000000000) (12504843/2000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-707110647/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1376804593/10000000000) := imul_px (-707110647/5000000000) (-1376804593/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1177619323/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-284876943/2500000000) := imul_px (-1177619323/10000000000) (-284876943/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-7712627331/2000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37510545557/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (25090093463/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (654850149/250000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4050497/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4067775/1048576) := imul_nn (4050497/1048576) (4067775/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (991/256) (8639/1048576) (by norm_num) hx31
  have hc31 : (-3754990751/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3699952873/5000000000) := cos_encl2 _ (991/256) (isub (-3754990751/5000000000) (-3699952873/5000000000) (imul_py (-7455070133/10000000000) (-1490963423/2000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-54911369/10000000000) (54911369/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1345279719/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-165083271/250000000) := sin_encl2 _ (991/256) (iadd (-1345279719/2000000000) (-165083271/250000000) (imul_py (-6664977819/10000000000) (-13017093/19531250) pt87.2 hd31.1 (by norm_num)) (imul_nx (-7677597/1250000000) (7677597/1250000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-269766683/2000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-40979753/312500000) := imul_px (-269766683/2000000000) (-40979753/312500000) hp31 hc31 (by norm_num)
  have hi31 : (-48323907/400000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-146273683/1250000000) := imul_px (-48323907/400000000) (-146273683/1250000000) hp31 hs31 (by norm_num)
  have hS31 : (-3991197007/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38821897653/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (5970498947/2500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1563988531/625000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (1022087/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1026425/262144) := imul_nn (1022087/262144) (1026425/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4001/1024) (2169/262144) (by norm_num) hx32
  have hc32 : (-908346369/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-715184641/1000000000) := cos_encl2 _ (4001/1024) (isub (-908346369/1250000000) (-715184641/1000000000) (imul_py (-901179009/1250000000) (-720918529/1000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-11199/1953125) (11199/1953125) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-6989592907/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-85875661/125000000) := sin_encl2 _ (4001/1024) (iadd (-6989592907/10000000000) (-85875661/125000000) (imul_py (-6929941501/10000000000) (-3464852143/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-29825703/5000000000) (29825703/5000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1284596707/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-155909747/1250000000) := imul_px (-1284596707/10000000000) (-155909747/1250000000) hp32 hc32 (by norm_num)
  have hi32 : (-308899513/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-37441667/312500000) := imul_px (-308899513/2500000000) (-37441667/312500000) hp32 hs32 (by norm_num)
  have hS32 : (-41196566777/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40069175629/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (2830799717/1250000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1489105197/625000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (515581/131072) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (517763/131072) := imul_nn (515581/131072) (517763/131072) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8073/2048) (1091/131072) (by norm_num) hx33
  have hc33 : (-7024629093/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-6904932107/10000000000) := cos_encl2 _ (8073/2048) (isub (-7024629093/10000000000) (-6904932107/10000000000) (imul_py (-6964901239/10000000000) (-6964659961/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-29863927/5000000000) (29863927/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7233637321/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-711744167/1000000000) := sin_encl2 _ (8073/2048) (iadd (-7233637321/10000000000) (-711744167/1000000000) (imul_py (-1435132757/2000000000) (-3587707603/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-1811673/312500000) (1811673/312500000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1222832041/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-118568797/1000000000) := imul_px (-1222832041/10000000000) (-118568797/1000000000) hp33 hc33 (by norm_num)
  have hi33 : (-251843147/2000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-611089641/5000000000) := imul_px (-251843147/2000000000) (-611089641/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-21209699409/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41254863599/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (21387182001/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (2260350387/1000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (519983/131072) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (522193/131072) := imul_nn (519983/131072) (522193/131072) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4071/1024) (1105/131072) (by norm_num) hx34
  have hc34 : (-6781674043/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-6656559529/10000000000) := cos_encl2 _ (4071/1024) (isub (-6781674043/10000000000) (-6656559529/10000000000) (imul_py (-419952261/625000000) (-1679749349/2500000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-62437867/10000000000) (62437867/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-3731425451/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1837323731/2500000000) := sin_encl2 _ (4071/1024) (iadd (-3731425451/5000000000) (-1837323731/2500000000) (imul_py (-7406204509/10000000000) (-7405941317/10000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-56646393/10000000000) (56646393/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-116304839/1000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-1125972087/10000000000) := imul_px (-116304839/1000000000) (-1125972087/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1279869347/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-310787461/2500000000) := imul_px (-1279869347/10000000000) (-310787461/2500000000) hp34 hs34 (by norm_num)
  have hS34 : (-5447805901/1250000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-21190417843/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (10053656327/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (10680177013/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4194059/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4211957/1048576) := imul_nn (4194059/1048576) (4211957/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8209/2048) (8949/1048576) (by norm_num) hx35
  have hc35 : (-6538440839/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-3204052927/5000000000) := cos_encl2 _ (8209/2048) (isub (-6538440839/10000000000) (-3204052927/5000000000) (imul_py (-3236695611/5000000000) (-6473155471/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-65049617/10000000000) (65049617/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-7677267843/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-7566496833/10000000000) := sin_encl2 _ (8209/2048) (iadd (-7677267843/10000000000) (-7566496833/10000000000) (imul_py (-7622021129/10000000000) (-7621743547/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-27623357/5000000000) (27623357/5000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-1105199351/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-1068227461/10000000000) := imul_px (-1105199351/10000000000) (-1068227461/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-259539289/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1261330553/10000000000) := imul_px (-259539289/2000000000) (-1261330553/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-44687646559/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-43449063147/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (18809616209/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (20099023473/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (2113645/524288) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (2122643/524288) := imul_nn (2113645/524288) (2122643/524288) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4137/1024) (4499/524288) (by norm_num) hx36
  have hc36 : (-629539747/1000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-6160896963/10000000000) := cos_encl2 _ (4137/1024) (isub (-629539747/1000000000) (-6160896963/10000000000) (imul_py (-3114130937/5000000000) (-6228032559/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-16783899/2500000000) (16783899/2500000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-7877048091/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-7769868597/10000000000) := sin_encl2 _ (4137/1024) (iadd (-7877048091/10000000000) (-7769868597/10000000000) (imul_py (-782360237/1000000000) (-3911657159/5000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-53445721/10000000000) (53445721/10000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-262308447/2500000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-1012541781/10000000000) := imul_px (-262308447/2500000000) (-1012541781/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-262568489/2000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1276975843/10000000000) := imul_px (-262568489/2000000000) (-1276975843/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-45736880347/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-694712577/156250000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (4374193441/2500000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1882204763/1000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (1064903/262144) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (1069369/262144) := imul_nn (1064903/262144) (1069369/262144) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8337/2048) (2233/262144) (by norm_num) hx37
  have hc37 : (-121058583/200000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2958112617/5000000000) := cos_encl2 _ (8337/2048) (isub (-121058583/200000000) (-2958112617/5000000000) (imul_py (-1196937151/2000000000) (-5984468629/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-13648679/2000000000) (13648679/2000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8062441679/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-7960193293/10000000000) := sin_encl2 _ (8337/2048) (iadd (-8062441679/10000000000) (-7960193293/10000000000) (imul_py (-1602292563/2000000000) (-8011172157/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-3186179/625000000) (3186179/625000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-99509639/1000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-191799599/2000000000) := imul_px (-99509639/1000000000) (-191799599/2000000000) hp37 hc37 (by norm_num)
  have hi37 : (-165682317/1250000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1290317577/10000000000) := imul_px (-165682317/1250000000) (-1290317577/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-46731976737/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-45420602923/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (4042828807/2500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (17531730053/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4290601/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4308951/1048576) := imul_nn (4290601/1048576) (4308951/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4199/1024) (9175/1048576) (by norm_num) hx38
  have hc38 : (-5815072281/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-5671595627/10000000000) := cos_encl2 _ (4199/1024) (isub (-5815072281/10000000000) (-5671595627/10000000000) (imul_py (-5743443887/10000000000) (-5743224021/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-35814197/5000000000) (35814197/5000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-823639273/1000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-4067784763/5000000000) := sin_encl2 _ (4199/1024) (iadd (-823639273/1000000000) (-4067784763/5000000000) (imul_py (-1637227563/2000000000) (-8185824441/10000000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-10050983/2000000000) (10050983/2000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-188666009/2000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-453536217/5000000000) := imul_px (-188666009/2000000000) (-453536217/5000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1336120403/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-52045677/400000000) := imul_px (-1336120403/10000000000) (-52045677/400000000) hp38 hs38 (by norm_num)
  have hS38 : (-23837653391/5000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-46327675357/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (593407793/400000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (507205879/312500000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4321271/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4339721/1048576) := imul_nn (4321271/1048576) (4339721/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4229/1024) (9225/1048576) (by norm_num) hx39
  have hc39 : (-1393663313/2500000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-5427504443/10000000000) := cos_encl2 _ (4229/1024) (isub (-1393663313/2500000000) (-5427504443/10000000000) (imul_py (-2750592647/5000000000) (-5500972401/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-36733979/5000000000) (36733979/5000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-335970533/400000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-8302145193/10000000000) := sin_encl2 _ (4229/1024) (iadd (-335970533/400000000) (-8302145193/10000000000) (imul_py (-4175432923/5000000000) (-521908917/625000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-48397479/10000000000) (48397479/10000000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-892659723/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-214186651/2500000000) := imul_px (-892659723/10000000000) (-214186651/2500000000) hp39 hc39 (by norm_num)
  have hi39 : (-33623993/250000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-655258303/5000000000) := imul_px (-33623993/250000000) (-655258303/5000000000) hp39 hs39 (by norm_num)
  have hS39 : (-9713593301/2000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-47184421961/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (2698047021/2000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (7460035761/5000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4351579/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4369829/1048576) := imul_nn (4351579/1048576) (4369829/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8517/2048) (9125/1048576) (by norm_num) hx40
  have hc40 : (-213295183/400000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-5184139743/10000000000) := cos_encl2 _ (8517/2048) (isub (-213295183/400000000) (-5184139743/10000000000) (imul_py (-5258359213/10000000000) (-1051632021/2000000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-37010181/5000000000) (37010181/5000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-1068952493/1250000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-422988923/500000000) := sin_encl2 _ (8517/2048) (iadd (-1068952493/1250000000) (-422988923/500000000) (imul_py (-8505860239/10000000000) (-1701107633/2000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-9151941/2000000000) (9151941/2000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-16862479/200000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-50497319/625000000) := imul_px (-16862479/200000000) (-50497319/625000000) hp40 hc40 (by norm_num)
  have hi40 : (-676065487/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-659235519/5000000000) := imul_px (-676065487/5000000000) (-659235519/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-9882218091/2000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-9598475813/2000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (12138104131/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (3400400121/2500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4380707/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4399069/1048576) := imul_nn (4380707/1048576) (4399069/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4287/1024) (9181/1048576) (by norm_num) hx41
  have hc41 : (-636918117/1250000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2471849247/5000000000) := cos_encl2 _ (4287/1024) (isub (-636918117/1250000000) (-2471849247/5000000000) (imul_py (-5019617919/10000000000) (-5019425511/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-75727017/10000000000) (75727017/10000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-173856963/200000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2151154063/2500000000) := sin_encl2 _ (4287/1024) (iadd (-173856963/200000000) (-2151154063/2500000000) (imul_py (-4324448981/5000000000) (-216214161/250000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-10987547/2500000000) (10987547/2500000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-397879907/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-380478073/5000000000) := imul_px (-397879907/5000000000) (-380478073/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1357595867/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-662230477/5000000000) := imul_px (-1357595867/10000000000) (-662230477/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-50206850269/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-48753335211/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (1347563533/1250000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (1227713953/1000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (2204567/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2213993/524288) := imul_nn (2204567/524288) (2213993/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (4315/1024) (4713/524288) (by norm_num) hx42
  have hc42 : (-2430115057/5000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4702132031/10000000000) := cos_encl2 _ (4315/1024) (isub (-2430115057/5000000000) (-4702132031/10000000000) (imul_py (-956255533/2000000000) (-14940889/31250000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-78952449/10000000000) (78952449/10000000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-4412941717/5000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4369783781/5000000000) := sin_encl2 _ (4315/1024) (iadd (-4412941717/5000000000) (-4369783781/5000000000) (imul_py (-8782902931/10000000000) (-1756509613/2000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-42980503/10000000000) (42980503/10000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-29998019/400000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-89379717/1250000000) := imul_px (-29998019/400000000) (-89379717/1250000000) hp42 hc42 (by norm_num)
  have hi42 : (-1361864627/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-265799453/2000000000) := imul_px (-1361864627/10000000000) (-265799453/2000000000) hp42 hs42 (by norm_num)
  have hS42 : (-6369600093/1250000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-49468372947/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (9418643637/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (2189628453/2000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (1109223/262144) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (1113881/262144) := imul_nn (1109223/262144) (1113881/262144) hT hL43 (by norm_num)
  have hd43 := dtrig _ (2171/512) (2329/262144) (by norm_num) hx43
  have hc43 : (-4627185989/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-178750349/400000000) := cos_encl2 _ (2171/512) (isub (-4627185989/10000000000) (-178750349/400000000) (imul_py (-2274031053/5000000000) (-284242663/625000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-79123883/10000000000) (79123883/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-8946311223/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-8657369/9765625) := sin_encl2 _ (2171/512) (iadd (-8946311223/10000000000) (-8657369/9765625) (imul_py (-8905904283/10000000000) (-2226388199/2500000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-2020347/500000000) (2020347/500000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-705639951/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-134307897/2000000000) := imul_px (-705639951/10000000000) (-134307897/2000000000) hp43 hc43 (by norm_num)
  have hi43 : (-1364301029/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1332203381/10000000000) := imul_px (-1364301029/10000000000) (-1332203381/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-10332488139/2000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-3133744527/625000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (503396413/625000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (2403984721/2500000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (4464011/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4482677/1048576) := imul_nn (4464011/1048576) (4482677/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (8737/2048) (9333/1048576) (by norm_num) hx44
  have hc44 : (-43963791/100000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4235629723/10000000000) := cos_encl2 _ (8737/2048) (isub (-43963791/100000000) (-4235629723/10000000000) (imul_py (-2158044947/5000000000) (-4315918929/10000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-40144603/5000000000) (40144603/5000000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9059023937/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-8981834677/10000000000) := sin_encl2 _ (8737/2048) (iadd (-9059023937/10000000000) (-8981834677/10000000000) (imul_py (-2255151991/2500000000) (-180405013/200000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-38415973/10000000000) (38415973/10000000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-165694937/2500000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-314587457/5000000000) := imul_px (-165694937/2500000000) (-314587457/5000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1365700607/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1334192417/10000000000) := imul_px (-1365700607/10000000000) (-1334192417/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-52325220443/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-25384543673/5000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (6688642001/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (8281746467/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (4490521/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4509415/1048576) := imul_nn (4490521/1048576) (4509415/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (8789/2048) (9447/1048576) (by norm_num) hx45
  have hc45 : (-2083957691/5000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-250205481/625000000) := cos_encl2 _ (8789/2048) (isub (-2083957691/5000000000) (-250205481/625000000) (imul_py (-4085684447/10000000000) (-4085518631/10000000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-16446187/2000000000) (16446187/2000000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-9164086253/10000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-9090097011/10000000000) := sin_encl2 _ (8789/2048) (iadd (-9164086253/10000000000) (-9090097011/10000000000) (imul_py (-1825455369/2000000000) (-9126906419/10000000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-575147/156250000) (575147/156250000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-310658357/5000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-293983017/5000000000) := imul_px (-310658357/5000000000) (-293983017/5000000000) hp45 hc45 (by norm_num)
  have hi45 : (-68305129/500000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-667534873/5000000000) := imul_px (-68305129/500000000) (-667534873/5000000000) hp45 hs45 (by norm_num)
  have hS45 : (-52946537157/10000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-2567852669/500000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (5322539421/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (6946676721/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4516449/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4535711/1048576) := imul_nn (4516449/1048576) (4535711/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (1105/256) (9631/1048576) (by norm_num) hx46
  have hc46 : (-985472889/2500000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-188612347/500000000) := cos_encl2 _ (1105/256) (isub (-985472889/2500000000) (-188612347/500000000) (imul_py (-3857150597/10000000000) (-3856987899/10000000000) pt132.1 hd46.1 (by norm_num)) (imul_nx (-84740959/10000000000) (84740959/10000000000) pt132.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-4630803431/5000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9190363093/10000000000) := sin_encl2 _ (1105/256) (iadd (-4630803431/5000000000) (-9190363093/10000000000) (imul_py (-9226179561/10000000000) (-4612895197/5000000000) pt132.2 hd46.1 (by norm_num)) (imul_nx (-35427301/10000000000) (35427301/10000000000) pt132.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-581200779/10000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-136982661/2500000000) := imul_px (-581200779/10000000000) (-136982661/2500000000) hp46 hc46 (by norm_num)
  have hi46 : (-341387697/2500000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-133492893/1000000000) := imul_px (-341387697/2500000000) (-133492893/1000000000) hp46 hs46 (by norm_num)
  have hS46 : (-3345483621/625000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-6488123003/1250000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (3956988633/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (5611747791/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have e1 := imul_nx (3218717271/1250000000) (3345483621/1250000000) hM hS46 (by norm_num)
  have e2 := imul_nn (1112903053/2500000000) (6339521333/10000000000) hT hI46 (by norm_num)
  have e3 := icmul (-13367617917/5000000000) (-3150601203/1250000000) (((46:ℕ)):ℝ) (by positivity) hr46 (by norm_num)
  have hPR : (1733057273/5000000000) ≤ PRe 46 σ t ∧ PRe 46 σ t ≤ (7898580677/10000000000) := iadd (1733057273/5000000000) (7898580677/10000000000) (iadd (1510067519/500000000) (33103390301/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1209392329/200000000) (-58393107027/10000000000) hT hS46 (by norm_num)
  have f2 := imul_py (-350734237/1250000000) (-1963037329/10000000000) hM hI46 (by norm_num)
  have f3 := icmul (-7851917031/1250000000) (-3070336539/500000000) (((46:ℕ)):ℝ) (by positivity) hi46 (by norm_num)
  have hPI : (2900151659/10000000000) ≤ PIm 46 σ t ∧ PIm 46 σ t ≤ (7228103117/10000000000) := isub (2900151659/10000000000) (7228103117/10000000000) (isub (-58506579121/10000000000) (-55587233131/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1733057273/5000000000)^2 ≤ PRe 46 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2900151659/10000000000)^2 ≤ PIm 46 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 46 σ t (1/2) (129/256) (723/640) (618417/4194304) (1733057273/5000000000) (2900151659/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp46.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨33, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp135 rp136 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1246177267/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5016012023/10000000000) := imul_nn (1246177267/2500000000) (5016012023/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (24716889/50000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4974716717/10000000000) := imul_nn (24716889/50000000) (4974716717/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3746177267/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15016012023/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (24716889/50000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4974716717/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp137 rp138 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (115830617/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1891781041/10000000000) := imul_nn (115830617/625000000) (1891781041/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5405348213/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1087831161/2000000000) := imul_nn (5405348213/10000000000) (1087831161/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (841899947/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2113474133/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10348726013/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5206936261/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp139 rp140 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (21765713/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (55773873/10000000000) := imul_nn (21765713/10000000000) (55773873/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2472913889/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (248648961/500000000) := imul_nn (2472913889/5000000000) (248648961/500000000) hp4 hs4 (by norm_num)
  have hS4 : (16859764653/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16963566937/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15294553791/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7693425871/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp141 rp142 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1088697563/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1048988101/10000000000) := imul_px (-1088697563/10000000000) (-1048988101/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2140845461/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1079238311/2500000000) := imul_nn (2140845461/5000000000) (1079238311/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1577106709/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3978644709/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19576244713/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9851902493/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp143 rp144 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1776186987/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1732663307/10000000000) := imul_px (-1776186987/10000000000) (-1732663307/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (723756749/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (365934433/1000000000) := imul_nn (723756749/2000000000) (365934433/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (13994880103/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14181915529/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11597514229/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5840787329/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp145 rp146 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-550774029/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2157977793/10000000000) := imul_px (-550774029/2500000000) (-2157977793/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3012904701/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1528249323/5000000000) := imul_nn (3012904701/10000000000) (1528249323/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11791783987/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1502992217/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26207933159/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13209823981/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp147 rp148 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2462198563/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2417951639/10000000000) := imul_px (-2462198563/10000000000) (-2417951639/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1238527147/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1260602591/5000000000) := imul_nn (1238527147/5000000000) (1260602591/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (583099089/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9605986097/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28684987453/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3617606643/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp149 rp150 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2612118391/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2568849341/10000000000) := imul_px (-2612118391/10000000000) (-2568849341/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1003651647/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2564443/12500000) := imul_nn (1003651647/5000000000) (2564443/12500000) hp9 hs9 (by norm_num)
  have hS9 : (6717467033/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1759284189/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30692290747/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3874050943/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp151 rp152 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2687438981/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1322799033/5000000000) := imul_px (-2687438981/10000000000) (-1322799033/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1597894663/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (410453891/2500000000) := imul_nn (1597894663/10000000000) (410453891/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1007507013/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (439153869/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3229018541/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8158555777/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp153 rp154 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-169483329/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2671962139/10000000000) := imul_px (-169483329/625000000) (-2671962139/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (310223973/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (641842649/5000000000) := imul_nn (310223973/2500000000) (641842649/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (329573697/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1719576551/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16765540651/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16958954203/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp155 rp156 h1 h2
  have hx12 : (2931159/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2943529/1048576) := imul_nn (2931159/1048576) (2943529/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5737/2048) (6185/1048576) (by norm_num) hx12
  have hc12 : (-1889231443/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1881323197/2000000000) := cos_encl2 _ (5737/2048) (isub (-1889231443/2000000000) (-1881323197/2000000000) (imul_py (-589154287/625000000) (-294572019/312500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19688623/10000000000) (19688623/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (656451427/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (678703759/2000000000) := sin_encl2 _ (5737/2048) (iadd (656451427/2000000000) (678703759/2000000000) (imul_nn (3337858931/10000000000) (3337916999/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-13900449/2500000000) (13900449/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-675132831/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-332905859/1250000000) := imul_px (-675132831/2500000000) (-332905859/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (185857721/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (970162109/10000000000) := imul_nn (185857721/2000000000) (970162109/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-172779567/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-943670321/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34460369907/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6977614103/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp157 rp158 h1 h2
  have hx13 : (3025737/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3038391/1048576) := imul_nn (3025737/1048576) (3038391/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2961/1024) (6327/1048576) (by norm_num) hx13
  have hc13 : (-9704073839/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1934808459/2000000000) := cos_encl2 _ (2961/1024) (isub (-9704073839/10000000000) (-1934808459/2000000000) (imul_py (-4844573129/5000000000) (-2422242469/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-14927581/10000000000) (14927581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2415444921/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (633104147/2500000000) := sin_encl2 _ (2961/1024) (iadd (2415444921/10000000000) (633104147/2500000000) (imul_nn (618477059/2500000000) (2473953273/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11692663/2000000000) (11692663/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2664595513/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1314932329/5000000000) := imul_px (-2664595513/10000000000) (-1314932329/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (328316387/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (139072847/2000000000) := imul_nn (328316387/5000000000) (139072847/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4046832049/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3573534979/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35117002681/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (142333739/40000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp159 rp160 h1 h2
  have hx14 : (3113101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3126131/1048576) := imul_nn (3113101/1048576) (3126131/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6093/2048) (6515/1048576) (by norm_num) hx14
  have hc14 : (-1974402777/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2462807423/2500000000) := cos_encl2 _ (6093/2048) (isub (-1974402777/2000000000) (-2462807423/2500000000) (imul_py (-2465429241/2500000000) (-9861526613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10296921/10000000000) (10296921/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (199495463/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (859270551/5000000000) := sin_encl2 _ (6093/2048) (iadd (199495463/1250000000) (859270551/5000000000) (imul_nn (207154551/1250000000) (828634199/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-478693/78125000) (478693/78125000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2611349129/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1289561447/5000000000) := imul_px (-2611349129/10000000000) (-1289561447/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (417834793/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (56823649/1250000000) := imul_nn (417834793/10000000000) (56823649/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-3329090589/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6152657873/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (17767418737/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18019011971/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp161 rp162 h1 h2
  have hx15 : (3194191/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3207857/1048576) := imul_nn (3194191/1048576) (3207857/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1563/512) (6833/1048576) (by norm_num) hx15
  have hc15 : (-9966329797/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4977276361/5000000000) := cos_encl2 _ (1563/512) (isub (-9966329797/10000000000) (-4977276361/5000000000) (imul_py (-4980273501/5000000000) (-9960335517/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1156559/2000000000) (1156559/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (205621897/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (952321377/10000000000) := sin_encl2 _ (1563/512) (iadd (205621897/2500000000) (952321377/10000000000) (imul_nn (887395061/10000000000) (55463369/625000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64907473/10000000000) (64907473/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2546219237/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-629111533/2500000000) := imul_px (-2546219237/10000000000) (-629111533/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (51979877/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (243301101/10000000000) := imul_nn (51979877/2500000000) (243301101/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1840880083/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1733820801/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (17871378491/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (36281325043/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp163 rp164 h1 h2
  have hx16 : (3270317/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3284307/1048576) := imul_nn (3270317/1048576) (3284307/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6401/2048) (6995/1048576) (by norm_num) hx16
  have hc16 : (-9999777543/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2499351631/2500000000) := cos_encl2 _ (6401/2048) (isub (-9999777543/10000000000) (-2499351631/2500000000) (imul_py (-4999351637/5000000000) (-9998480793/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1074269/10000000000) (1074269/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (94332309/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7116801/312500000) := sin_encl2 _ (6401/2048) (iadd (94332309/10000000000) (7116801/312500000) (imul_nn (80516589/5000000000) (161036763/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66700869/10000000000) (66700869/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2473016799/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2445794061/10000000000) := imul_px (-2473016799/10000000000) (-2445794061/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (923109/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (440009/78125000) := imul_nn (923109/400000000) (440009/78125000) hp16 hs16 (by norm_num)
  have hS16 : (-5838708607/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5557449033/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35765834707/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7267529239/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp165 rp166 h1 h2
  have hx17 : (3341863/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3356121/1048576) := imul_nn (3341863/1048576) (3356121/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6541/2048) (7129/1048576) (by norm_num) hx17
  have hc17 : (-156092207/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9982568311/10000000000) := cos_encl2 _ (6541/2048) (isub (-156092207/156250000) (-9982568311/10000000000) (imul_py (-499317509/500000000) (-9986119379/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-887767/2500000000) (887767/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-590206889/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-227202767/5000000000) := sin_encl2 _ (6541/2048) (iadd (-590206889/10000000000) (-227202767/5000000000) (imul_py (-65289031/1250000000) (-20892007/400000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-67894641/10000000000) (67894641/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2396241409/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1184062719/5000000000) := imul_px (-2396241409/10000000000) (-1184062719/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-35392697/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-53898419/5000000000) := imul_px (-35392697/2500000000) (-53898419/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14073658623/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-842688969/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (35624263919/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (36229849357/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp167 rp168 h1 h2
  have hx18 : (3409323/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3423829/1048576) := imul_nn (3409323/1048576) (3423829/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6673/2048) (7253/1048576) (by norm_num) hx18
  have hc18 : (-9940027721/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4961840673/5000000000) := cos_encl2 _ (6673/2048) (isub (-9940027721/10000000000) (-4961840673/5000000000) (imul_py (-9931973333/10000000000) (-4965867867/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2013597/2500000000) (2013597/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1233133111/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1095706337/10000000000) := sin_encl2 _ (6673/2048) (iadd (-1233133111/10000000000) (-1095706337/10000000000) (imul_py (-1164433653/10000000000) (-232881159/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34349729/5000000000) (34349729/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1158292483/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1143403413/5000000000) := imul_px (-1158292483/5000000000) (-1143403413/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-143694651/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-15780867/625000000) := imul_px (-143694651/5000000000) (-15780867/625000000) hp18 hs18 (by norm_num)
  have hS18 : (-16390243589/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1576983033/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (35336874617/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7195471097/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp169 rp170 h1 h2
  have hx19 : (3473277/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3487875/1048576) := imul_nn (3473277/1048576) (3487875/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3399/1024) (7299/1048576) (by norm_num) hx19
  have hc19 : (-1231844937/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-393196247/400000000) := cos_encl2 _ (3399/1024) (isub (-1231844937/1250000000) (-393196247/400000000) (imul_py (-4921226031/5000000000) (-9842213609/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-6153717/5000000000) (6153717/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-918300327/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1699533781/10000000000) := sin_encl2 _ (3399/1024) (iadd (-918300327/5000000000) (-1699533781/10000000000) (imul_py (-442022159/2500000000) (-1768045799/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-34256009/5000000000) (34256009/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1117491961/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-275481229/1250000000) := imul_px (-1117491961/5000000000) (-275481229/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-52065869/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-381032857/10000000000) := imul_px (-52065869/1250000000) (-381032857/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-18625227511/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-8986840081/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (6984069533/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (8899080657/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp171 rp172 h1 h2
  have hx20 : (3533909/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3549099/1048576) := imul_nn (3533909/1048576) (3549099/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6917/2048) (7595/1048576) (by norm_num) hx20
  have hc20 : (-9740088613/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9705983631/10000000000) := cos_encl2 _ (6917/2048) (isub (-9740088613/10000000000) (-9705983631/10000000000) (imul_py (-194463273/200000000) (-4861454297/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-16924963/10000000000) (16924963/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2407109653/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-566548891/2500000000) := sin_encl2 _ (6917/2048) (iadd (-2407109653/10000000000) (-566548891/2500000000) (imul_py (-2336683257/10000000000) (-58415549/250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-17606599/2500000000) (17606599/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2152613729/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1060058877/5000000000) := imul_px (-2152613729/10000000000) (-1060058877/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-106396923/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-495014377/10000000000) := imul_px (-106396923/2000000000) (-495014377/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-519446031/250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5023449479/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (687767261/200000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (35101308251/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp173 rp174 h1 h2
  have hx21 : (1795633/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1803215/524288) := imul_nn (1795633/524288) (1803215/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7029/2048) (3791/524288) (by norm_num) hx21
  have hc21 : (-480080881/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9559939817/10000000000) := cos_encl2 _ (7029/2048) (isub (-480080881/500000000) (-9559939817/10000000000) (imul_py (-9580903951/10000000000) (-4790326743/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-20713669/10000000000) (20713669/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2933937653/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1397654177/5000000000) := sin_encl2 _ (7029/2048) (iadd (-2933937653/10000000000) (-1397654177/5000000000) (imul_py (-89520639/312500000) (-2864585559/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-13855441/2000000000) (13855441/2000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-258809467/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-509278481/2500000000) := imul_px (-258809467/1250000000) (-509278481/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-316334547/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-119129653/2000000000) := imul_px (-316334547/5000000000) (-119129653/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1428019811/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-138318199/62500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (8438923489/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (17252829993/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp175 rp176 h1 h2
  have hx22 : (1823171/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1830973/524288) := imul_nn (1823171/524288) (1830973/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7137/2048) (3901/524288) (by norm_num) hx22
  have hc22 : (-9441631751/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9391285849/10000000000) := cos_encl2 _ (7137/2048) (isub (-9441631751/10000000000) (-9391285849/10000000000) (imul_py (-9416589131/10000000000) (-9416328469/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-1252131/500000000) (1252131/500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-858937947/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-659105819/2000000000) := sin_encl2 _ (7137/2048) (iadd (-858937947/2500000000) (-659105819/2000000000) (imul_py (-134627481/400000000) (-1682796929/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-70064763/10000000000) (70064763/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-994402567/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1954455527/10000000000) := imul_px (-994402567/5000000000) (-1954455527/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-72371397/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-171461213/2500000000) := imul_px (-72371397/1000000000) (-171461213/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-2483712211/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24085367367/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (16515989993/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (16909907567/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp177 rp178 h1 h2
  have hx23 : (231159/65536) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (232137/65536) := imul_nn (231159/65536) (232137/65536) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7239/2048) (489/65536) (by norm_num) hx23
  have hc23 : (-9265934931/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4604258851/5000000000) := cos_encl2 _ (7239/2048) (isub (-9265934931/10000000000) (-4604258851/5000000000) (imul_py (-9237354889/10000000000) (-577318609/625000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-14290021/5000000000) (14290021/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-3899234963/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-940319601/2500000000) := sin_encl2 _ (7239/2048) (iadd (-3899234963/10000000000) (-940319601/2500000000) (imul_py (-3830309997/10000000000) (-383020337/1000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-34462483/5000000000) (34462483/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-190856251/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1873643847/10000000000) := imul_px (-190856251/1000000000) (-1873643847/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-803149787/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-153060381/2000000000) := imul_px (-803149787/10000000000) (-153060381/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1337284231/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-12979505607/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (32228830199/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (33054513229/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp179 rp180 h1 h2
  have hx24 : (1874241/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1882303/524288) := imul_nn (1874241/524288) (1882303/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7337/2048) (4031/524288) (by norm_num) hx24
  have hc24 : (-4538188861/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-9010484597/10000000000) := cos_encl2 _ (7337/2048) (isub (-4538188861/5000000000) (-9010484597/10000000000) (imul_py (-9043564809/10000000000) (-904329751/1000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-32812913/10000000000) (32812913/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1084327603/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4198120967/10000000000) := sin_encl2 _ (7337/2048) (iadd (-1084327603/2500000000) (-4198120967/10000000000) (imul_py (-4267778761/10000000000) (-2133826309/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-69531651/10000000000) (69531651/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-365970289/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-44853813/250000000) := imul_px (-365970289/2000000000) (-44853813/250000000) hp24 hc24 (by norm_num)
  have hi24 : (-874427439/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-417961389/5000000000) := imul_px (-874427439/10000000000) (-417961389/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-5715107213/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13876581867/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (783860069/250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (32218590451/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp181 rp182 h1 h2
  have hx25 : (949285/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (953307/262144) := imul_nn (949285/262144) (953307/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (929/256) (2011/262144) (by norm_num) hx25
  have hc25 : (-2217965267/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4399879111/5000000000) := cos_encl2 _ (929/256) (isub (-2217965267/2500000000) (-4399879111/5000000000) (imul_py (-2208984911/2500000000) (-4417839823/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-2245089/625000000) (2245089/625000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1187580637/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4614617481/10000000000) := sin_encl2 _ (929/256) (iadd (-1187580637/2500000000) (-4614617481/10000000000) (imul_py (-4682538907/10000000000) (-2341200561/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-67783641/10000000000) (67783641/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-438050631/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1716243891/10000000000) := imul_px (-438050631/2500000000) (-1716243891/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-469097019/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-90000303/1000000000) := imul_px (-469097019/5000000000) (-90000303/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30327738589/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-235755261/80000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (15208104361/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (31318587421/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp183 rp184 h1 h2
  have hx26 : (1921553/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1929711/524288) := imul_nn (1921553/524288) (1929711/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3761/1024) (4079/524288) (by norm_num) hx26
  have hc26 : (-1082639377/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8582023381/10000000000) := cos_encl2 _ (3761/1024) (isub (-1082639377/1250000000) (-8582023381/10000000000) (imul_py (-4310849833/5000000000) (-8621438731/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-788307/200000000) (788307/200000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-513326883/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4998960559/10000000000) := sin_encl2 _ (3761/1024) (iadd (-513326883/1000000000) (-4998960559/10000000000) (imul_py (-5066191359/10000000000) (-506603803/1000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-67077471/10000000000) (67077471/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-838552351/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-820386011/5000000000) := imul_px (-838552351/5000000000) (-820386011/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-62124141/625000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-95573669/1000000000) := imul_px (-62124141/625000000) (-95573669/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32004843291/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31110179647/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (14711111233/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (30362850731/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp185 rp186 h1 h2
  have hx27 : (30371/8192) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (30501/8192) := imul_nn (30371/8192) (30501/8192) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7609/2048) (65/8192) (by norm_num) hx27
  have hc27 : (-4220919519/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4177720347/5000000000) := cos_encl2 _ (7609/2048) (isub (-4220919519/5000000000) (-4177720347/5000000000) (imul_py (-4199386029/5000000000) (-4199253837/5000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-2153349/500000000) (2153349/500000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-5494405191/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1072190607/2000000000) := sin_encl2 _ (7609/2048) (iadd (-5494405191/10000000000) (-1072190607/2000000000) (imul_py (-5427764543/10000000000) (-5427593683/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-8330081/1250000000) (8330081/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-801925891/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-156712871/1000000000) := imul_px (-801925891/5000000000) (-156712871/1000000000) hp27 hc27 (by norm_num)
  have hi27 : (-6524209/62500000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-201097793/2000000000) := imul_px (-6524209/62500000) (-201097793/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33608695073/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32677308357/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (14189174513/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (14678680883/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp187 rp188 h1 h2
  have hx28 : (3930425/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (3947207/1048576) := imul_nn (3930425/1048576) (3947207/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7693/2048) (8391/1048576) (by norm_num) hx28
  have hc28 : (-4107650793/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1624546473/2000000000) := cos_encl2 _ (7693/2048) (isub (-4107650793/5000000000) (-1624546473/2000000000) (imul_py (-8169147757/10000000000) (-4084443097/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-46153829/10000000000) (46153829/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1166591159/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-570202749/1000000000) := sin_encl2 _ (7693/2048) (iadd (-1166591159/2000000000) (-570202749/1000000000) (imul_py (-5767583977/10000000000) (-1441849827/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-32685909/5000000000) (32685909/5000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1532469689/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-59824197/400000000) := imul_px (-1532469689/10000000000) (-59824197/400000000) hp28 hc28 (by norm_num)
  have hi28 : (-1088070579/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-209978121/2000000000) := imul_px (-1088070579/10000000000) (-209978121/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (-17570582381/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17086456641/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (27290278447/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (28307471161/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp189 rp190 h1 h2
  have hx29 : (3971801/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3988775/1048576) := imul_nn (3971801/1048576) (3988775/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (3887/1024) (8487/1048576) (by norm_num) hx29
  have hc29 : (-3991983009/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7885186583/10000000000) := cos_encl2 _ (3887/1024) (isub (-3991983009/5000000000) (-7885186583/10000000000) (imul_py (-1983676563/2500000000) (-7934446349/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-24629883/5000000000) (24629883/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1230061539/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6021663953/10000000000) := sin_encl2 _ (3887/1024) (iadd (-1230061539/2000000000) (-6021663953/10000000000) (imul_py (-12172171/20000000) (-1521471537/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-12844439/2000000000) (12844439/2000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-11431353/78125000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1426223749/10000000000) := imul_px (-11431353/78125000) (-1426223749/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-563580261/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1089161309/10000000000) := imul_px (-563580261/5000000000) (-1089161309/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-18302188973/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35599137031/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1046524717/400000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (6804577463/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp191 rp192 h1 h2
  have hx30 : (4012215/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4029257/1048576) := imul_nn (4012215/1048576) (4029257/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7853/2048) (8521/1048576) (by norm_num) hx30
  have hc30 : (-242062589/312500000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7641934913/10000000000) := cos_encl2 _ (7853/2048) (isub (-242062589/312500000) (-7641934913/10000000000) (imul_py (-7694095903/10000000000) (-3846920929/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-10381389/2000000000) (10381389/2000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3225040757/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3162411089/5000000000) := sin_encl2 _ (7853/2048) (iadd (-3225040757/5000000000) (-3162411089/5000000000) (imul_py (-6387557299/10000000000) (-6387346393/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-12504843/2000000000) (12504843/2000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1395556239/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1358633539/10000000000) := imul_px (-1395556239/10000000000) (-1358633539/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-145259621/1250000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-562234279/5000000000) := imul_px (-145259621/1250000000) (-562234279/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-7599986837/2000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-3695777057/1000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (25001040957/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (13046920647/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp193 rp194 h1 h2
  have hx31 : (4050497/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4067775/1048576) := imul_nn (4050497/1048576) (4067775/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (991/256) (8639/1048576) (by norm_num) hx31
  have hc31 : (-3754990751/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3699952873/5000000000) := cos_encl2 _ (991/256) (isub (-3754990751/5000000000) (-3699952873/5000000000) (imul_py (-7455070133/10000000000) (-1490963423/2000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-54911369/10000000000) (54911369/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1345279719/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-165083271/250000000) := sin_encl2 _ (991/256) (iadd (-1345279719/2000000000) (-165083271/250000000) (imul_py (-6664977819/10000000000) (-13017093/19531250) pt87.2 hd31.1 (by norm_num)) (imul_nx (-7677597/1250000000) (7677597/1250000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-33271527/250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1293879157/10000000000) := imul_px (-33271527/250000000) (-1293879157/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-149000069/1250000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-288649357/2500000000) := imul_px (-149000069/1250000000) (-288649357/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-7866159053/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38251649727/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (4761808081/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (12469621933/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp195 rp196 h1 h2
  have hx32 : (1022087/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1026425/262144) := imul_nn (1022087/262144) (1026425/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4001/1024) (2169/262144) (by norm_num) hx32
  have hc32 : (-908346369/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-715184641/1000000000) := cos_encl2 _ (4001/1024) (isub (-908346369/1250000000) (-715184641/1000000000) (imul_py (-901179009/1250000000) (-720918529/1000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-11199/1953125) (11199/1953125) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-6989592907/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-85875661/125000000) := sin_encl2 _ (4001/1024) (iadd (-6989592907/10000000000) (-85875661/125000000) (imul_py (-6929941501/10000000000) (-3464852143/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-29825703/5000000000) (29825703/5000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-633661459/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-76906643/625000000) := imul_px (-633661459/5000000000) (-76906643/625000000) hp32 hc32 (by norm_num)
  have hi32 : (-1218983141/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-236404497/2000000000) := imul_px (-1218983141/10000000000) (-236404497/2000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40598118183/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-7896431203/2000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (1411878579/625000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (23757221381/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp197 rp198 h1 h2
  have hx33 : (515581/131072) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (517763/131072) := imul_nn (515581/131072) (517763/131072) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8073/2048) (1091/131072) (by norm_num) hx33
  have hc33 : (-7024629093/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-6904932107/10000000000) := cos_encl2 _ (8073/2048) (isub (-7024629093/10000000000) (-6904932107/10000000000) (imul_py (-6964901239/10000000000) (-6964659961/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-29863927/5000000000) (29863927/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7233637321/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-711744167/1000000000) := sin_encl2 _ (8073/2048) (iadd (-7233637321/10000000000) (-711744167/1000000000) (imul_py (-1435132757/2000000000) (-3587707603/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-1811673/312500000) (1811673/312500000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-301560991/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-1169603559/10000000000) := imul_px (-301560991/2500000000) (-1169603559/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1242134103/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1205599849/10000000000) := imul_px (-1242134103/10000000000) (-1205599849/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-41804362147/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-20325879787/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (21347923161/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (5637905383/2500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (4001657583/2000000000) (648090087/312500000) hM hS33 (by norm_num)
  have e2 := imul_nn (6004103389/2500000000) (509525699/200000000) hT hI33 (by norm_num)
  have e3 := icmul (-9951512703/2500000000) (-38596917447/10000000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (4218650659/10000000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (7618250287/10000000000) := iadd (4218650659/10000000000) (7618250287/10000000000) (iadd (44024701471/10000000000) (23107583867/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-47225865363/10000000000) (-571665369/125000000) hT hS33 (by norm_num)
  have f2 := imul_py (-2237543699/2000000000) (-1050718093/1000000000) hM hI33 (by norm_num)
  have f3 := icmul (-40990425399/10000000000) (-39784795017/10000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (383263823/1250000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (3222457187/5000000000) := isub (383263823/1250000000) (3222457187/5000000000) (isub (-36718684433/10000000000) (-1381820441/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4218650659/10000000000)^2 ≤ PRe 33 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (383263823/1250000000)^2 ≤ PIm 33 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 33 σ t (129/256) (65/128) (723/640) (2880923/16777216) (4218650659/10000000000) (383263823/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨47, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt199.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt199.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt199.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt199.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4981995933/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5011789253/10000000000) := imul_nn (4981995933/10000000000) (5011789253/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4974701881/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2502249599/5000000000) := imul_nn (4974701881/10000000000) (2502249599/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14981995933/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15011789253/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4974701881/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2502249599/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt200.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt200.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt200.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt200.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1833224911/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (934698581/5000000000) := imul_nn (1833224911/10000000000) (934698581/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (679886119/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2736049459/5000000000) := imul_nn (679886119/1250000000) (2736049459/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4203805211/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3376237283/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10413790833/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2619149529/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt201.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt201.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt201.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt201.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-898207/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (11792961/5000000000) := imul_px (-898207/1000000000) (11792961/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (497294019/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2500009821/5000000000) := imul_nn (497294019/1000000000) (2500009821/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8403119387/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16904772337/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15386731023/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7738308879/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt202.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt202.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt202.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt202.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1127696007/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-543395177/5000000000) := imul_px (-1127696007/10000000000) (-543395177/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (537562467/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4336386249/10000000000) := imul_nn (537562467/1250000000) (4336386249/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15678542767/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15817981983/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19687230759/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19813004007/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt203.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt203.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt203.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt203.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1818758831/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1775449943/10000000000) := imul_px (-1818758831/10000000000) (-1775449943/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (362948163/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (367018433/1000000000) := imul_nn (362948163/1000000000) (367018433/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (54139781/39062500) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (351063301/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23316712389/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23483188337/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt204.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt204.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt204.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt204.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-561720279/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-27513109/125000000) := imul_px (-561720279/2500000000) (-27513109/125000000) hp7 hc7 (by norm_num)
  have hi7 : (1508142993/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (306057191/1000000000) := imul_nn (1508142993/5000000000) (306057191/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (580645141/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (296037083/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (210663987/80000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26543760247/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt205.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt205.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt205.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt205.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2506759471/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2462164807/10000000000) := imul_px (-2506759471/10000000000) (-2462164807/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (309135257/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (20141271/80000000) := imul_nn (309135257/1250000000) (20141271/80000000) hp8 hs8 (by norm_num)
  have hS8 : (9106143349/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9379318513/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28806080431/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14530709561/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt206.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt206.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt206.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt206.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-531086629/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1305946911/5000000000) := imul_px (-531086629/2000000000) (-1305946911/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (998859183/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (510582641/2500000000) := imul_nn (998859183/5000000000) (510582641/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1612677551/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6767424691/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30803798797/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15551874843/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt207.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt207.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt207.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt207.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2729122837/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2686900591/10000000000) := imul_px (-2729122837/10000000000) (-2686900591/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1583231719/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (162775849/1000000000) := imul_nn (1583231719/10000000000) (162775849/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (3721587367/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (40805241/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8096757629/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2045719261/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt208.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt208.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt208.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt208.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2751290963/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-338917709/1250000000) := imul_px (-2751290963/10000000000) (-338917709/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (122201607/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (19767739/156250000) := imul_nn (122201607/1000000000) (19767739/156250000) hp11 hs11 (by norm_num)
  have hS11 : (242574101/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (342295607/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16804523293/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2124790217/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt209.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt209.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt209.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt209.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1368861449/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-675118601/2500000000) := imul_px (-1368861449/5000000000) (-675118601/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (45341713/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (947543399/10000000000) := imul_nn (45341713/500000000) (947543399/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-883713247/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-166411497/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17257940423/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34944186871/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (379793/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (381423/131072) := imul_nn (379793/131072) (381423/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5947/2048) (815/131072) (by norm_num) hx13
  have hc13 : (-9733269617/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4851894497/5000000000) := cos_encl2 _ (5947/2048) (isub (-9733269617/10000000000) (-4851894497/5000000000) (imul_py (-2429655811/2500000000) (-9718435367/10000000000) pt210.1 hd13.1 (by norm_num)) (imul_px (-14646373/10000000000) (14646373/10000000000) pt210.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (286877583/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (483185231/2000000000) := sin_encl2 _ (5947/2048) (iadd (286877583/1250000000) (483185231/2000000000) (imul_nn (2355450641/10000000000) (1177748089/5000000000) pt210.2 hd13.1 (by norm_num)) (imul_nx (-60429977/10000000000) (60429977/10000000000) pt210.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-674881183/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1332257203/5000000000) := imul_px (-674881183/2500000000) (-1332257203/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (157544533/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (167514429/2500000000) := imul_nn (157544533/2500000000) (167514429/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2233475613/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1997903191/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17573029489/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35614244587/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1562865/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1569551/524288) := imul_nn (1562865/524288) (1569551/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3059/1024) (3343/524288) (by norm_num) hx14
  have hc14 : (-989101087/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9871212343/10000000000) := cos_encl2 _ (3059/1024) (isub (-989101087/1000000000) (-9871212343/10000000000) (imul_py (-4940606021/5000000000) (-9881011171/10000000000) pt211.1 hd14.1 (by norm_num)) (imul_px (-2449707/2500000000) (2449707/2500000000) pt211.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1473729143/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (399942717/2500000000) := sin_encl2 _ (3059/1024) (iadd (1473729143/10000000000) (399942717/2500000000) (imul_nn (307346877/2000000000) (768382813/5000000000) pt211.2 hd14.1 (by norm_num)) (imul_nx (-31502621/5000000000) (31502621/5000000000) pt211.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1321742637/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2611134161/10000000000) := imul_px (-1321742637/5000000000) (-2611134161/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (389830993/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (21377849/500000000) := imul_nn (389830993/10000000000) (21377849/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-14220873/20000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6606940543/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35535889971/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36041801567/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (200469/65536) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (201323/65536) := imul_nn (200469/65536) (201323/65536) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3139/1024) (427/65536) (by norm_num) hx15
  have hc15 : (-2493991909/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9965840781/10000000000) := cos_encl2 _ (3139/1024) (isub (-2493991909/2500000000) (-9965840781/10000000000) (imul_py (-9971010031/10000000000) (-4985399193/5000000000) pt212.1 hd15.1 (by norm_num)) (imul_px (-991521/2000000000) (991521/2000000000) pt212.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (347955617/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (412929839/5000000000) := sin_encl2 _ (3139/1024) (iadd (347955617/5000000000) (412929839/5000000000) (imul_nn (38043869/500000000) (190223383/2500000000) pt212.2 hd15.1 (by norm_num)) (imul_nx (-32483073/5000000000) (32483073/5000000000) pt212.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-643946307/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2546091331/10000000000) := imul_px (-643946307/2500000000) (-2546091331/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (177792681/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (213236173/10000000000) := imul_nn (177792681/10000000000) (213236173/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-302694429/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4576515937/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8928420663/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1812751887/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1642153/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1648983/524288) := imul_nn (1642153/524288) (1648983/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1607/512) (3415/524288) (by norm_num) hx16
  have hc16 : (-5000073797/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9999554963/10000000000) := cos_encl2 _ (1607/512) (isub (-5000073797/5000000000) (-9999554963/10000000000) (imul_py (-4999978673/5000000000) (-9999745211/10000000000) pt213.1 hd16.1 (by norm_num)) (imul_px (-23781/1250000000) (23781/1250000000) pt213.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-17964277/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (94343423/10000000000) := sin_encl2 _ (1607/512) (iadd (-17964277/5000000000) (94343423/10000000000) (imul_nn (7301781/2500000000) (5841549/2000000000) pt213.2 hd16.1 (by norm_num)) (imul_nx (-32567839/5000000000) (32567839/5000000000) pt213.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2500038091/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-618239693/2500000000) := imul_px (-2500038091/10000000000) (-618239693/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-8982143/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (23585867/10000000000) := imul_px (-8982143/10000000000) (23585867/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12186259819/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5812995323/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35704700509/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (36278623607/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (419515/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (421317/131072) := imul_nn (419515/131072) (421317/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6569/2048) (901/131072) (by norm_num) hx17
  have hc17 : (-9982804693/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2493377941/2500000000) := cos_encl2 _ (6569/2048) (isub (-9982804693/10000000000) (-2493377941/2500000000) (imul_py (-1995655221/2000000000) (-311813761/312500000) pt214.1 hd17.1 (by norm_num)) (imul_nx (-1132147/2500000000) (1132147/2500000000) pt214.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-29095313/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-590184233/10000000000) := sin_encl2 _ (6569/2048) (iadd (-29095313/400000000) (-590184233/10000000000) (imul_py (-41174457/625000000) (-329387873/5000000000) pt214.2 hd17.1 (by norm_num)) (imul_nx (-68591513/10000000000) (68591513/10000000000) pt214.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2421187223/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2392307149/10000000000) := imul_px (-2421187223/10000000000) (-2392307149/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-88208177/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-141565177/10000000000) := imul_px (-88208177/5000000000) (-141565177/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7303723521/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2803659559/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (7105656831/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3613705843/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3423789/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3438035/1048576) := imul_nn (3423789/1048576) (3438035/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6701/2048) (7123/1048576) (by norm_num) hx18
  have hc18 : (-9923957281/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-619129073/625000000) := cos_encl2 _ (6701/2048) (isub (-9923957281/10000000000) (-619129073/625000000) (imul_py (-9915125609/10000000000) (-247872421/250000000) pt215.1 hd18.1 (by norm_num)) (imul_nx (-1103959/1250000000) (1103959/1250000000) pt215.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1367462963/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1232725629/10000000000) := sin_encl2 _ (6701/2048) (iadd (-1367462963/10000000000) (-1232725629/10000000000) (imul_py (-260021859/2000000000) (-1300079297/10000000000) pt215.2 hd18.1 (by norm_num)) (imul_nx (-16838417/2500000000) (16838417/2500000000) pt215.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-292387563/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-230866683/1000000000) := imul_px (-292387563/1250000000) (-230866683/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-322314297/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-17955873/625000000) := imul_px (-322314297/10000000000) (-17955873/625000000) hp18 hs18 (by norm_num)
  have hS18 : (-8473273773/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-130615717/80000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (17602984929/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (17924882231/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3487477/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3502347/1048576) := imul_nn (3487477/1048576) (3502347/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3413/1024) (7435/1048576) (by norm_num) hx19
  have hc19 : (-245771239/250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9803623381/10000000000) := cos_encl2 _ (3413/1024) (isub (-245771239/250000000) (-9803623381/10000000000) (imul_py (-4908679933/5000000000) (-392684523/400000000) pt216.1 hd19.1 (by norm_num)) (imul_nx (-6744847/5000000000) (6744847/5000000000) pt216.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1972094639/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-366565097/2000000000) := sin_encl2 _ (3413/1024) (iadd (-1972094639/10000000000) (-366565097/2000000000) (imul_py (-76099359/400000000) (-1902436149/10000000000) pt216.2 hd19.1 (by norm_num)) (imul_nx (-8701333/1250000000) (8701333/1250000000) pt216.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2255353137/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2223383721/10000000000) := imul_px (-2255353137/10000000000) (-2223383721/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-226214927/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-207835113/5000000000) := imul_px (-226214927/5000000000) (-207835113/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19201900683/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9275174173/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (8688385001/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (8858523559/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3548321/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3563359/1048576) := imul_nn (3548321/1048576) (3563359/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6945/2048) (7519/1048576) (by norm_num) hx20
  have hc20 : (-4854008161/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-386894109/400000000) := cos_encl2 _ (6945/2048) (isub (-4854008161/5000000000) (-386894109/400000000) (imul_py (-969030909/1000000000) (-9690059957/10000000000) pt217.1 hd20.1 (by norm_num)) (imul_nx (-553351/312500000) (553351/312500000) pt217.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-253888069/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-599961261/2500000000) := sin_encl2 _ (6945/2048) (iadd (-253888069/1000000000) (-599961261/2500000000) (imul_py (-2469394611/10000000000) (-2469331123/10000000000) pt217.2 hd20.1 (by norm_num)) (imul_nx (-69486079/10000000000) (69486079/10000000000) pt217.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2170779863/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2137640837/10000000000) := imul_px (-2170779863/10000000000) (-2137640837/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-567711353/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-26518919/500000000) := imul_px (-567711353/10000000000) (-26518919/500000000) hp20 hs20 (by norm_num)
  have hS20 : (-10686340273/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20687989183/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (34185828651/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2181482241/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1802999/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1810697/524288) := imul_nn (1802999/524288) (1810697/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3529/1024) (3849/524288) (by norm_num) hx21
  have hc21 : (-597587823/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-37176169/39062500) := cos_encl2 _ (3529/1024) (isub (-597587823/625000000) (-37176169/39062500) (imul_py (-38157523/40000000) (-4769561841/5000000000) pt218.1 hd21.1 (by norm_num)) (imul_nx (-11012209/5000000000) (11012209/5000000000) pt218.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1535034043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-732480677/2500000000) := sin_encl2 _ (3529/1024) (iadd (-1535034043/5000000000) (-732480677/2500000000) (imul_py (-150001791/500000000) (-1499977487/5000000000) pt218.2 hd21.1 (by norm_num)) (imul_nx (-35016133/5000000000) (35016133/5000000000) pt218.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1043235493/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-2052247511/10000000000) := imul_px (-1043235493/5000000000) (-2052247511/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-334972103/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-126360489/2000000000) := imul_px (-334972103/5000000000) (-126360489/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-5864787883/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-11370118347/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6703176889/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (34271913411/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3661255/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3676729/1048576) := imul_nn (3661255/1048576) (3676729/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3583/1024) (7737/1048576) (by norm_num) hx22
  have hc22 : (-187876067/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4670958843/5000000000) := cos_encl2 _ (3583/1024) (isub (-187876067/200000000) (-4670958843/5000000000) (imul_py (-374719521/400000000) (-9367733011/10000000000) pt219.1 hd22.1 (by norm_num)) (imul_nx (-1032613/400000000) (1032613/400000000) pt219.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1783903977/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1714733923/5000000000) := sin_encl2 _ (3583/1024) (iadd (-1783903977/5000000000) (-1714733923/5000000000) (imul_py (-3498685521/10000000000) (-3498590279/10000000000) pt219.2 hd22.1 (by norm_num)) (imul_nx (-69122433/10000000000) (69122433/10000000000) pt219.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-2002767021/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1967798369/10000000000) := imul_px (-2002767021/10000000000) (-1967798369/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-3042639/40000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-180597321/2500000000) := imul_px (-3042639/40000000) (-180597321/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-25461918553/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24708035063/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6551044939/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (33549524127/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3713853/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3729603/1048576) := imul_nn (3713853/1048576) (3729603/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7269/2048) (7875/1048576) (by norm_num) hx23
  have hc23 : (-2302509309/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4575109729/5000000000) := cos_encl2 _ (7269/2048) (isub (-2302509309/2500000000) (-4575109729/5000000000) (imul_py (-2295064449/2500000000) (-4589999449/5000000000) pt220.1 hd23.1 (by norm_num)) (imul_nx (-372243/125000000) (372243/125000000) pt220.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-403415247/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-389614977/1000000000) := sin_encl2 _ (7269/2048) (iadd (-403415247/1000000000) (-389614977/1000000000) (imul_py (-3965207033/10000000000) (-3965095207/10000000000) pt220.2 hd23.1 (by norm_num)) (imul_nx (-68945437/10000000000) (68945437/10000000000) pt220.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-384085393/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1884725143/10000000000) := imul_px (-384085393/2000000000) (-1884725143/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-841179573/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-802513149/10000000000) := imul_px (-841179573/10000000000) (-802513149/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13691172759/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13296380103/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (15957022561/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (16373505489/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3764605/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3780227/1048576) := imul_nn (3764605/1048576) (3780227/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (921/256) (7811/1048576) (by norm_num) hx24
  have hc24 : (-1802147691/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4472437323/5000000000) := cos_encl2 _ (921/256) (isub (-1802147691/2000000000) (-4472437323/5000000000) (imul_py (-8977931097/10000000000) (-2244420501/2500000000) pt221.1 hd24.1 (by norm_num)) (imul_nx (-16403679/5000000000) (16403679/5000000000) pt221.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-13972039/31250000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4337174371/10000000000) := sin_encl2 _ (921/256) (iadd (-13972039/31250000) (-4337174371/10000000000) (imul_py (-4404174523/10000000000) (-550506541/1250000000) pt221.2 hd24.1 (by norm_num)) (imul_nx (-66877957/10000000000) (66877957/10000000000) pt221.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1839310427/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-90166849/500000000) := imul_px (-1839310427/10000000000) (-90166849/500000000) hp24 hc24 (by norm_num)
  have hi24 : (-228162583/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-874398719/10000000000) := imul_px (-228162583/2500000000) (-874398719/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-5844331189/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-14198048593/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (3100139479/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (31872612259/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3812961/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3829151/1048576) := imul_nn (3812961/1048576) (3829151/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7463/2048) (8095/1048576) (by norm_num) hx25
  have hc25 : (-4400614683/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8726613169/10000000000) := cos_encl2 _ (7463/2048) (isub (-4400614683/5000000000) (-8726613169/10000000000) (imul_py (-8764051849/10000000000) (-4381895343/5000000000) pt222.1 hd25.1 (by norm_num)) (imul_nx (-37177517/10000000000) (37177517/10000000000) pt222.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-610425367/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4747942579/10000000000) := sin_encl2 _ (7463/2048) (iadd (-610425367/1250000000) (-4747942579/10000000000) (imul_py (-4815744511/10000000000) (-1203900251/2500000000) pt222.2 hd25.1 (by norm_num)) (imul_nx (-2706337/400000000) (2706337/400000000) pt222.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1760247343/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1723513299/10000000000) := imul_px (-1760247343/10000000000) (-1723513299/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-976681403/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-58607661/625000000) := imul_px (-976681403/10000000000) (-58607661/625000000) hp25 hs25 (by norm_num)
  have hS25 : (-3872737911/1250000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-6023922097/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (30024713387/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (30934889683/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (3859421/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3875875/1048576) := imul_nn (3859421/1048576) (3875875/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3777/1024) (8227/1048576) (by norm_num) hx26
  have hc26 : (-8582291993/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4250213769/5000000000) := cos_encl2 _ (3777/1024) (isub (-8582291993/10000000000) (-4250213769/5000000000) (imul_py (-1708298243/2000000000) (-2135307079/2500000000) pt223.1 hd26.1 (by norm_num)) (imul_nx (-20400389/5000000000) (20400389/5000000000) pt223.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-263364851/500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-160409561/312500000) := sin_encl2 _ (3777/1024) (iadd (-263364851/500000000) (-160409561/312500000) (imul_py (-1300070379/2500000000) (-325007591/625000000) pt223.2 hd26.1 (by norm_num)) (imul_nx (-4188469/625000000) (4188469/625000000) pt223.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1683127083/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-411496817/2500000000) := imul_px (-1683127083/10000000000) (-411496817/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-516501319/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-993953187/10000000000) := imul_px (-516501319/5000000000) (-993953187/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32665030371/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31765597753/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (28991710749/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1871308531/625000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (3904057/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3920327/1048576) := imul_nn (3904057/1048576) (3920327/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7641/2048) (8135/1048576) (by norm_num) hx27
  have hc27 : (-4178031877/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-516848063/625000000) := cos_encl2 _ (7641/2048) (isub (-4178031877/5000000000) (-516848063/625000000) (imul_py (-2078235367/2500000000) (-4156345647/5000000000) pt224.1 hd27.1 (by norm_num)) (imul_nx (-21561143/5000000000) (21561143/5000000000) pt224.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-5622820431/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5493667217/10000000000) := sin_encl2 _ (7641/2048) (iadd (-5622820431/10000000000) (-5493667217/10000000000) (imul_py (-2779163731/5000000000) (-2779080093/5000000000) pt224.2 hd27.1 (by norm_num)) (imul_nx (-64492969/10000000000) (64492969/10000000000) pt224.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1608126353/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1571120003/10000000000) := imul_px (-1608126353/10000000000) (-1571120003/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-54105653/500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-208746319/2000000000) := imul_px (-54105653/500000000) (-208746319/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (-8568289181/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8334179439/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (27909597689/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (28897204901/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (1973407/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1981793/524288) := imul_nn (1973407/524288) (1981793/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7725/2048) (4193/524288) (by norm_num) hx28
  have hc28 : (-63477947/78125000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2007658979/2500000000) := cos_encl2 _ (7725/2048) (isub (-63477947/78125000) (-2007658979/2500000000) (imul_py (-1615607147/2000000000) (-8077777397/10000000000) pt225.1 hd28.1 (by norm_num)) (imul_nx (-47141481/10000000000) (47141481/10000000000) pt225.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1489780469/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-5829724977/10000000000) := sin_encl2 _ (7725/2048) (iadd (-1489780469/2500000000) (-5829724977/10000000000) (imul_py (-5894517681/10000000000) (-1473582293/2500000000) pt225.2 hd28.1 (by norm_num)) (imul_nx (-12920839/2000000000) (12920839/2000000000) pt225.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1535515227/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-749010023/5000000000) := imul_px (-1535515227/10000000000) (-749010023/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1126168961/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1087466169/10000000000) := imul_px (-1126168961/10000000000) (-1087466169/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35808671951/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17417368901/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3347928591/1250000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (6952434683/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (1994387/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2002797/524288) := imul_nn (1994387/524288) (2002797/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7807/2048) (4205/524288) (by norm_num) hx29
  have hc29 : (-3942722771/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3892764853/5000000000) := cos_encl2 _ (7807/2048) (isub (-3942722771/5000000000) (-3892764853/5000000000) (imul_py (-1567122727/2000000000) (-7835361613/10000000000) pt226.1 hd29.1 (by norm_num)) (imul_nx (-49831907/10000000000) (49831907/10000000000) pt226.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-6275988813/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-768762431/1250000000) := sin_encl2 _ (7807/2048) (iadd (-6275988813/10000000000) (-768762431/1250000000) (imul_py (-6213144049/10000000000) (-1553236053/2500000000) pt226.2 hd29.1 (by norm_num)) (imul_nx (-15711191/2500000000) (15711191/2500000000) pt226.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-183036439/1250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-285368729/2000000000) := imul_px (-183036439/1250000000) (-285368729/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1165422689/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1127120523/10000000000) := imul_px (-1165422689/10000000000) (-1127120523/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-37272963463/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36261581447/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (25618006039/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (26682618209/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4028589/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4045651/1048576) := imul_nn (4028589/1048576) (4045651/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7885/2048) (8531/1048576) (by norm_num) hx30
  have hc30 : (-1529258949/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7540164307/10000000000) := cos_encl2 _ (7885/2048) (isub (-1529258949/2000000000) (-7540164307/10000000000) (imul_py (-379667759/500000000) (-14830281/19531250) pt227.1 hd30.1 (by norm_num)) (imul_nx (-10587913/2000000000) (10587913/2000000000) pt227.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-6568770927/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6444999601/10000000000) := sin_encl2 _ (7885/2048) (iadd (-6568770927/10000000000) (-6444999601/10000000000) (imul_py (-6506992941/10000000000) (-6506777587/10000000000) pt227.2 hd30.1 (by norm_num)) (imul_nx (-30888993/5000000000) (30888993/5000000000) pt227.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-698008577/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1358469153/10000000000) := imul_px (-698008577/5000000000) (-1358469153/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1199288963/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-232231893/2000000000) := imul_px (-1199288963/10000000000) (-232231893/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-38668980617/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-188100253/50000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (6104679269/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3190182343/1250000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (2033705/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2042327/524288) := imul_nn (2033705/524288) (2042327/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (7961/2048) (4311/524288) (by norm_num) hx31
  have hc31 : (-7402496229/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7290680071/10000000000) := cos_encl2 _ (7961/2048) (isub (-7402496229/10000000000) (-7290680071/10000000000) (imul_py (-734671233/1000000000) (-734646397/1000000000) pt228.1 hd31.1 (by norm_num)) (imul_nx (-55783899/10000000000) (55783899/10000000000) pt228.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-6844641971/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3361797383/5000000000) := sin_encl2 _ (7961/2048) (iadd (-6844641971/10000000000) (-3361797383/5000000000) (imul_py (-6784233041/10000000000) (-424000231/625000000) pt228.2 hd31.1 (by norm_num)) (imul_nx (-6040893/1000000000) (6040893/1000000000) pt228.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1329528477/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-258399199/2000000000) := imul_px (-1329528477/10000000000) (-258399199/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1229334827/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-595750837/5000000000) := imul_px (-1229334827/10000000000) (-595750837/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-19999254547/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-7782409319/2000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (23189382249/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2432995707/1000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4105383/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4122457/1048576) := imul_nn (4105383/1048576) (4122457/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8035/2048) (8537/1048576) (by norm_num) hx32
  have hc32 : (-1788548891/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1759810761/2500000000) := cos_encl2 _ (8035/2048) (isub (-1788548891/2500000000) (-1759810761/2500000000) (imul_py (-7096836907/10000000000) (-7096601701/10000000000) pt229.1 hd32.1 (by norm_num)) (imul_nx (-57358657/10000000000) (57358657/10000000000) pt229.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-3551491743/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1397438389/2000000000) := sin_encl2 _ (8035/2048) (iadd (-3551491743/5000000000) (-1397438389/2000000000) (imul_py (-7045204463/10000000000) (-880621371/1250000000) pt229.2 hd32.1 (by norm_num)) (imul_nx (-57779023/10000000000) (57779023/10000000000) pt229.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-316173997/2500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1227640013/10000000000) := imul_px (-316173997/2500000000) (-1227640013/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1255642879/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1218562331/10000000000) := imul_px (-1255642879/10000000000) (-1218562331/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-20631602541/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-2508730413/625000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (2193373937/1000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (23111394739/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4141523/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4159021/1048576) := imul_nn (4141523/1048576) (4159021/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4053/1024) (8749/1048576) (by norm_num) hx33
  have hc33 : (-3454589369/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-848417509/1250000000) := cos_encl2 _ (4053/1024) (isub (-3454589369/5000000000) (-848417509/1250000000) (imul_py (-6848378597/10000000000) (-6848140213/10000000000) pt230.1 hd33.1 (by norm_num)) (imul_nx (-60800141/10000000000) (60800141/10000000000) pt230.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-3672047809/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-361478019/500000000) := sin_encl2 _ (4053/1024) (iadd (-3672047809/5000000000) (-361478019/500000000) (imul_py (-910869353/1250000000) (-3643350587/5000000000) pt230.2 hd33.1 (by norm_num)) (imul_nx (-28570397/5000000000) (28570397/5000000000) pt230.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-150341837/1250000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-46619821/400000000) := imul_px (-150341837/1250000000) (-46619821/400000000) hp33 hc33 (by norm_num)
  have hi33 : (-639222037/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1241431869/10000000000) := imul_px (-639222037/5000000000) (-1241431869/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-21232969889/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41305182133/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (322738989/156250000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (2186996287/1000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (1044299/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1048757/262144) := imul_nn (1044299/262144) (1048757/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (511/128) (2229/262144) (by norm_num) hx34
  have hc34 : (-1664818943/2500000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-6531208457/10000000000) := cos_encl2 _ (511/128) (isub (-1664818943/2500000000) (-6531208457/10000000000) (imul_py (-6595361327/10000000000) (-3297561451/5000000000) pt231.1 hd34.1 (by norm_num)) (imul_nx (-12782889/2000000000) (12782889/2000000000) pt231.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7395321/9765625) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-3730188391/5000000000) := sin_encl2 _ (511/128) (iadd (-7395321/9765625) (-3730188391/5000000000) (imul_py (-7516728609/10000000000) (-7516456877/10000000000) pt231.2 hd34.1 (by norm_num)) (imul_nx (-11216019/2000000000) (11216019/2000000000) pt231.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-285514311/2500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-1104768669/10000000000) := imul_px (-285514311/2500000000) (-1104768669/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1298726969/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1261939591/10000000000) := imul_px (-1298726969/10000000000) (-1261939591/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-21803998511/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-21204975401/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (19356568327/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (20608023279/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (2105767/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2114649/524288) := imul_nn (2105767/524288) (2114649/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8243/2048) (4441/524288) (by norm_num) hx35
  have hc35 : (-6411431499/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1570068971/2500000000) := cos_encl2 _ (8243/2048) (isub (-6411431499/10000000000) (-1570068971/2500000000) (imul_py (-6345967523/10000000000) (-317286993/500000000) pt232.1 hd35.1 (by norm_num)) (imul_nx (-8182997/1250000000) (8182997/1250000000) pt232.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-972773501/1250000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1534880653/2000000000) := sin_encl2 _ (8243/2048) (iadd (-972773501/1250000000) (-1534880653/2000000000) (imul_py (-3864217133/5000000000) (-7728157007/10000000000) pt232.2 hd35.1 (by norm_num)) (imul_nx (-26876871/5000000000) (26876871/5000000000) pt232.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-67733177/625000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-1046918281/10000000000) := imul_px (-67733177/625000000) (-1046918281/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-164428901/1250000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-319829623/2500000000) := imul_px (-164428901/1250000000) (-319829623/2500000000) hp35 hs35 (by norm_num)
  have hS35 : (-22345863927/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-43456869083/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (18041137119/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (19328704787/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4244873/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4262519/1048576) := imul_nn (4244873/1048576) (4262519/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (2077/512) (8823/1048576) (by norm_num) hx36
  have hc36 : (-123284327/200000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-1507654721/2500000000) := cos_encl2 _ (2077/512) (isub (-123284327/200000000) (-1507654721/2500000000) (imul_py (-762190693/1250000000) (-609730969/1000000000) pt233.1 hd36.1 (by norm_num)) (imul_nx (-33345403/5000000000) (33345403/5000000000) pt233.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-7977224603/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-1968582897/2500000000) := sin_encl2 _ (2077/512) (iadd (-7977224603/10000000000) (-1968582897/2500000000) (imul_py (-1585183677/2000000000) (-3962818903/5000000000) pt233.2 hd36.1 (by norm_num)) (imul_nx (-25653109/5000000000) (25653109/5000000000) pt233.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-1027370249/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-495565307/5000000000) := imul_px (-1027370249/10000000000) (-495565307/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-83096159/625000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-323536077/2500000000) := imul_px (-83096159/625000000) (-323536077/2500000000) hp36 hs36 (by norm_num)
  have hS36 : (-45719098103/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-44447999697/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (668463943/400000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (18034560479/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (267335/65536) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (268473/65536) := imul_nn (267335/65536) (268473/65536) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2093/512) (569/65536) (by norm_num) hx37
  have hc37 : (-5917339169/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-5776248137/10000000000) := cos_encl2 _ (2093/512) (isub (-5917339169/10000000000) (-5776248137/10000000000) (imul_py (-5846903841/10000000000) (-1169336693/2000000000) pt234.1 hd37.1 (by norm_num)) (imul_nx (-137569/19531250) (137569/19531250) pt234.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8163329571/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8061495227/10000000000) := sin_encl2 _ (2093/512) (iadd (-8163329571/10000000000) (-8061495227/10000000000) (imul_py (-2028141321/2500000000) (-4056129757/5000000000) pt234.2 hd37.1 (by norm_num)) (imul_nx (-50764287/10000000000) (50764287/10000000000) pt234.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-972805513/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-936308231/10000000000) := imul_px (-972805513/10000000000) (-936308231/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1342044419/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-653369121/5000000000) := imul_px (-1342044419/10000000000) (-653369121/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-364780497/78125000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-5673038491/1250000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (3842388539/2500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (16727822237/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4308561/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4326831/1048576) := imul_nn (4308561/1048576) (4326831/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8433/2048) (9135/1048576) (by norm_num) hx38
  have hc38 : (-354679559/625000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-13825847/25000000) := cos_encl2 _ (8433/2048) (isub (-354679559/625000000) (-13825847/25000000) (imul_py (-2801356089/5000000000) (-2801249783/5000000000) pt235.1 hd38.1 (by norm_num)) (imul_nx (-36080383/5000000000) (36080383/5000000000) pt235.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-260371937/312500000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8233968073/10000000000) := sin_encl2 _ (8433/2048) (iadd (-260371937/312500000) (-8233968073/10000000000) (imul_py (-258846631/312500000) (-1656555573/2000000000) pt235.2 hd38.1 (by norm_num)) (imul_nx (-762653/156250000) (762653/156250000) pt235.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-920586691/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-884480877/10000000000) := imul_px (-920586691/10000000000) (-884480877/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1351614063/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-26337581/200000000) := imul_px (-1351614063/10000000000) (-26337581/200000000) hp38 hs38 (by norm_num)
  have hS38 : (-47612490307/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-9253757761/2000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (14017940093/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (15410943187/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (542465/131072) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (544767/131072) := imul_nn (542465/131072) (544767/131072) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4247/1024) (1151/131072) (by norm_num) hx39
  have hc39 : (-5427720771/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-2639586811/5000000000) := cos_encl2 _ (4247/1024) (isub (-5427720771/10000000000) (-2639586811/5000000000) (imul_py (-1070710081/2000000000) (-1338335997/2500000000) pt236.1 hd39.1 (by norm_num)) (imul_nx (-37085183/5000000000) (37085183/5000000000) pt236.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-4246641549/5000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-1679786749/2000000000) := sin_encl2 _ (4247/1024) (iadd (-4246641549/5000000000) (-1679786749/2000000000) (imul_py (-8446271253/10000000000) (-844594559/1000000000) pt236.2 hd39.1 (by norm_num)) (imul_nx (-9402369/2000000000) (9402369/2000000000) pt236.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-217282919/2500000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-833332173/10000000000) := imul_px (-217282919/2500000000) (-833332173/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-680007473/5000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1325794947/10000000000) := imul_px (-680007473/5000000000) (-1325794947/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-48481621983/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-23551060489/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (12657925147/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (176064353/125000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4369405/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4387843/1048576) := imul_nn (4369405/1048576) (4387843/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (1069/256) (9219/1048576) (by norm_num) hx40
  have hc40 : (-5187796597/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-5036475019/10000000000) := cos_encl2 _ (1069/256) (isub (-5187796597/10000000000) (-5036475019/10000000000) (imul_py (-25561173/50000000) (-639004627/1250000000) pt237.1 hd40.1 (by norm_num)) (imul_nx (-75561997/10000000000) (75561997/10000000000) pt237.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-1727884937/2000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-2137299941/2500000000) := sin_encl2 _ (1069/256) (iadd (-1727884937/2000000000) (-2137299941/2500000000) (imul_py (-8594478309/10000000000) (-429707307/500000000) pt237.2 hd40.1 (by norm_num)) (imul_nx (-5618297/1250000000) (5618297/1250000000) pt237.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-164052671/2000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-784943303/10000000000) := imul_px (-164052671/2000000000) (-784943303/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-683007067/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-666203751/5000000000) := imul_px (-683007067/5000000000) (-666203751/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-24650942669/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-47887064281/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (11291911013/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (6376370369/5000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (274935/65536) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (276105/65536) := imul_nn (274935/65536) (276105/65536) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4305/1024) (585/65536) (by norm_num) hx41
  have hc41 : (-2472398979/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4788645847/10000000000) := cos_encl2 _ (4305/1024) (isub (-2472398979/5000000000) (-4788645847/10000000000) (imul_py (-4866818851/10000000000) (-2433312477/5000000000) pt238.1 hd41.1 (by norm_num)) (imul_nx (-77979107/10000000000) (77979107/10000000000) pt238.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-4389617921/5000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4346000771/5000000000) := sin_encl2 _ (4305/1024) (iadd (-4389617921/5000000000) (-4346000771/5000000000) (imul_py (-8735792711/10000000000) (-8735444673/10000000000) pt238.2 hd41.1 (by norm_num)) (imul_nx (-43443131/10000000000) (43443131/10000000000) pt238.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-772248307/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-2948359/40000000) := imul_px (-772248307/10000000000) (-2948359/40000000) hp41 hc41 (by norm_num)
  have hi41 : (-171385921/1250000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-167238961/1250000000) := imul_px (-171385921/1250000000) (-167238961/1250000000) hp41 hs41 (by norm_num)
  have hS41 : (-10014826729/2000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-48624154031/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (1984164729/2000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (228296581/200000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (2213541/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2222939/524288) := imul_nn (2213541/524288) (2222939/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8665/2048) (4699/524288) (by norm_num) hx42
  have hc42 : (-4709927071/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4550863613/10000000000) := cos_encl2 _ (8665/2048) (isub (-4709927071/10000000000) (-4550863613/10000000000) (imul_py (-4630488333/10000000000) (-4630302351/10000000000) pt239.1 hd42.1 (by norm_num)) (imul_nx (-39719369/5000000000) (39719369/5000000000) pt239.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-4452414527/5000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4410735171/5000000000) := sin_encl2 _ (8665/2048) (iadd (-4452414527/5000000000) (-4410735171/5000000000) (imul_py (-4431663847/5000000000) (-4431485851/5000000000) pt239.2 hd42.1 (by norm_num)) (imul_nx (-518767/125000000) (518767/125000000) pt239.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-72675819/1000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-346017423/5000000000) := imul_px (-72675819/1000000000) (-346017423/5000000000) hp42 hc42 (by norm_num)
  have hi42 : (-1374046211/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1341451951/10000000000) := imul_px (-1374046211/10000000000) (-1341451951/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-10160178367/2000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-49316188877/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (4273388717/5000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (10073377099/10000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (4455379/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4473901/1048576) := imul_nn (4455379/1048576) (4473901/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (545/128) (9261/1048576) (by norm_num) hx43
  have hc43 : (-111754227/250000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2155648267/5000000000) := cos_encl2 _ (545/128) (isub (-111754227/250000000) (-2155648267/5000000000) (imul_py (-4390818433/10000000000) (-4390647181/10000000000) pt240.1 hd43.1 (by norm_num)) (imul_nx (-79350647/10000000000) (79350647/10000000000) pt240.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-4511625149/5000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-8945340661/10000000000) := sin_encl2 _ (545/128) (iadd (-4511625149/5000000000) (-8945340661/10000000000) (imul_py (-4492235343/5000000000) (-8984120273/10000000000) pt240.2 hd43.1 (by norm_num)) (imul_nx (-9694903/2500000000) (9694903/2500000000) pt240.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-681695073/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-80984621/1250000000) := imul_px (-681695073/10000000000) (-80984621/1250000000) hp43 hc43 (by norm_num)
  have hi43 : (-68801707/500000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1344254597/10000000000) := imul_px (-68801707/500000000) (-1344254597/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-12870646727/2500000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-9992813169/2000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (3585371647/5000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (4364561251/5000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1120585/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1125303/262144) := imul_nn (1120585/262144) (1125303/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (8773/2048) (2359/262144) (by norm_num) hx44
  have hc44 : (-4238711331/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4074852131/10000000000) := cos_encl2 _ (8773/2048) (isub (-4238711331/10000000000) (-4074852131/10000000000) (imul_py (-4156865887/10000000000) (-166267903/400000000) pt241.1 hd44.1 (by norm_num)) (imul_nx (-20461361/2500000000) (20461361/2500000000) pt241.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9132486319/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9057303859/10000000000) := sin_encl2 _ (8773/2048) (iadd (-9132486319/10000000000) (-9057303859/10000000000) (imul_py (-9095079219/10000000000) (-9094710959/10000000000) pt241.2 hd44.1 (by norm_num)) (imul_nx (-374071/100000000) (374071/100000000) pt241.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-319505207/5000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-605292461/10000000000) := imul_px (-319505207/5000000000) (-605292461/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-21512117/156250000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-336350717/2500000000) := imul_px (-21512117/156250000) (-336350717/2500000000) hp44 hs44 (by norm_num)
  have hS44 : (-26060798661/5000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-25284679153/5000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (2896983903/5000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (3691859817/5000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (4508857/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4527943/1048576) := imul_nn (4508857/1048576) (4527943/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (8825/2048) (9543/1048576) (by norm_num) hx45
  have hc45 : (-1002082101/2500000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-3840751249/10000000000) := cos_encl2 _ (8825/2048) (isub (-1002082101/2500000000) (-3840751249/10000000000) (imul_py (-3924621093/10000000000) (-12263933/31250000) pt242.1 hd45.1 (by norm_num)) (imul_nx (-83707311/10000000000) (83707311/10000000000) pt242.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-4616699687/5000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-4580791593/5000000000) := sin_encl2 _ (8825/2048) (iadd (-4616699687/5000000000) (-4580791593/5000000000) (imul_py (-4598840867/5000000000) (-4598650413/5000000000) pt242.2 hd45.1 (by norm_num)) (imul_nx (-892941/250000000) (892941/250000000) pt242.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-59752687/1000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-564094177/10000000000) := imul_px (-59752687/1000000000) (-564094177/10000000000) hp45 hc45 (by norm_num)
  have hi45 : (-1376435179/10000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1345568977/10000000000) := imul_px (-1376435179/10000000000) (-1345568977/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-1647472631/312500000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-51133452483/10000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (4417532627/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (6038150657/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4534937/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4554087/1048576) := imul_nn (4534937/1048576) (4554087/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (2219/512) (9575/1048576) (by norm_num) hx46
  have hc46 : (-188961921/500000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-451171973/1250000000) := cos_encl2 _ (2219/512) (isub (-188961921/500000000) (-451171973/1250000000) (imul_py (-738876823/2000000000) (-3694230089/10000000000) pt243.1 hd46.1 (by norm_num)) (imul_nx (-16970861/2000000000) (16970861/2000000000) pt243.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-2331571799/2500000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-4629214871/5000000000) := sin_encl2 _ (2219/512) (iadd (-2331571799/2500000000) (-4629214871/5000000000) (imul_py (-464627609/500000000) (-4646082379/5000000000) pt243.2 hd46.1 (by norm_num)) (imul_nx (-4216877/1250000000) (4216877/1250000000) pt243.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-557218859/10000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-5242731/100000000) := imul_px (-557218859/10000000000) (-5242731/100000000) hp46 hc46 (by norm_num)
  have hi46 : (-1375087393/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1344815823/10000000000) := imul_px (-1375087393/10000000000) (-1344815823/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-53276343051/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-51657725583/10000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (1521222617/5000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (2346667417/5000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp245 rp246 h1 h2
  have hx47 : (1140139/262144) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (1144917/262144) := imul_nn (1140139/262144) (1144917/262144) hT hL47 (by norm_num)
  have hd47 := dtrig _ (4463/1024) (2389/262144) (by norm_num) hx47
  have hc47 : (-142076773/400000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-3380810213/10000000000) := cos_encl2 _ (4463/1024) (isub (-142076773/400000000) (-3380810213/10000000000) (imul_py (-433304593/1250000000) (-1733146397/5000000000) pt244.1 hd47.1 (by norm_num)) (imul_nx (-85482581/10000000000) (85482581/10000000000) pt244.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-1882311921/2000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-9347988651/10000000000) := sin_encl2 _ (4463/1024) (iadd (-1882311921/2000000000) (-9347988651/10000000000) (imul_py (-4689984443/5000000000) (-937957937/1000000000) pt244.2 hd47.1 (by norm_num)) (imul_nx (-31590719/10000000000) (31590719/10000000000) pt244.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-259050609/5000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-242890061/5000000000) := imul_px (-259050609/5000000000) (-242890061/5000000000) hp47 hc47 (by norm_num)
  have hi47 : (-686409241/5000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-671594497/5000000000) := imul_px (-686409241/5000000000) (-671594497/5000000000) hp47 hs47 (by norm_num)
  have hS47 : (-53794444269/10000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-10428701141/2000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (13043959/78125000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (41876823/125000000) := SI_step 46 hI46 hi47 (by norm_num)
  have e1 := imul_nx (25868067283/10000000000) (5379444427/2000000000) hM hS47 (by norm_num)
  have e2 := imul_nn (1886156471/10000000000) (475040211/1250000000) hT hI47 (by norm_num)
  have e3 := icmul (-12175378623/5000000000) (-11415832867/5000000000) (((47:ℕ)):ℝ) (by positivity) hr47 (by norm_num)
  have hPR : (850866627/2500000000) ≤ PRe 47 σ t ∧ PRe 47 σ t ≤ (7865878089/10000000000) := iadd (850866627/2500000000) (7865878089/10000000000) (iadd (13877111877/5000000000) (30697543823/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-30511536359/5000000000) (-58905866601/10000000000) hT hS47 (by norm_num)
  have f2 := imul_py (-41876823/250000000) (-207072849/2500000000) hM hI47 (by norm_num)
  have f3 := icmul (-32261234327/5000000000) (-31564941359/5000000000) (((47:ℕ)):ℝ) (by positivity) hi47 (by norm_num)
  have hPI : (733775349/2500000000) ≤ PIm 47 σ t ∧ PIm 47 σ t ≤ (7291674973/10000000000) := isub (733775349/2500000000) (7291674973/10000000000) (isub (-30097390661/5000000000) (-57230793681/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (850866627/2500000000)^2 ≤ PRe 47 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (733775349/2500000000)^2 ≤ PIm 47 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 47 σ t (1/2) (129/256) (363/320) (2447211/16777216) (850866627/2500000000) (733775349/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp47.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨35, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp135 rp136 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt199.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt199.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt199.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt199.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4968524857/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (624779689/1250000000) := imul_nn (4968524857/10000000000) (624779689/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (155039079/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (499096717/1000000000) := imul_nn (155039079/312500000) (499096717/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (14968524857/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1874779689/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (155039079/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (499096717/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp137 rp138 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt200.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt200.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt200.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt200.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1825374707/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1861391801/10000000000) := imul_nn (1825374707/10000000000) (1861391801/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (270789889/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5448665627/10000000000) := imul_nn (270789889/500000000) (5448665627/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4198474891/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16859629313/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2594262077/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10439632797/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp139 rp140 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt201.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt201.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt201.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt201.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-4466781/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4691709/2000000000) := imul_px (-4466781/5000000000) (4691709/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1236520957/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (99460337/200000000) := imul_nn (1236520957/2500000000) (99460337/200000000) hp4 hs4 (by norm_num)
  have hS4 : (8392483001/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8441543929/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1915391517/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15412649647/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp141 rp142 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt202.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt202.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt202.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt202.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-560314241/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1079979379/10000000000) := imul_px (-560314241/5000000000) (-1079979379/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4273548267/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4309209141/10000000000) := imul_nn (4273548267/10000000000) (4309209141/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (195804219/125000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15803108479/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19596680403/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4930464697/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp143 rp144 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt203.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt203.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt203.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt203.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1806073697/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-352613363/2000000000) := imul_px (-1806073697/10000000000) (-352613363/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (720833459/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1822293113/5000000000) := imul_nn (720833459/2000000000) (1822293113/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (13858263823/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (219375651/156250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11600423849/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11683222507/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp145 rp146 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt204.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt204.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt204.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt204.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1114933427/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2184381641/10000000000) := imul_px (-1114933427/5000000000) (-2184381641/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2993445657/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3037396063/10000000000) := imul_nn (2993445657/10000000000) (3037396063/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11628396969/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11855660023/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5238858671/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26403841077/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp147 rp148 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt205.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt205.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt205.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt205.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-248648021/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-244224579/1000000000) := imul_px (-248648021/1000000000) (-244224579/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (1226537359/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2497291439/10000000000) := imul_nn (1226537359/5000000000) (2497291439/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9141916759/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9413414233/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28647368073/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7225283129/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp149 rp150 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt206.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt206.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt206.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt206.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-526547841/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1294786107/5000000000) := imul_px (-526547841/2000000000) (-1294786107/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1980645587/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2024876339/10000000000) := imul_nn (1980645587/10000000000) (2024876339/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3254588777/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6823842019/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1531400683/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6185201771/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp151 rp152 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt207.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt207.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt207.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt207.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2704686151/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1331420623/5000000000) := imul_px (-2704686151/10000000000) (-1331420623/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1569054969/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1613183469/10000000000) := imul_nn (1569054969/10000000000) (1613183469/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3804491403/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4161000773/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32197068629/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8134798081/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp153 rp154 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt208.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt208.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt208.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt208.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2725641009/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2686063233/10000000000) := imul_px (-2725641009/10000000000) (-2686063233/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1210622943/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (78333787/625000000) := imul_nn (1210622943/10000000000) (78333787/625000000) hp11 hs11 (by norm_num)
  have hS11 : (539425197/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (73746877/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8351922893/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8448133229/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp155 rp156 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt209.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt209.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt209.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt209.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1355638531/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-668597099/2500000000) := imul_px (-1355638531/5000000000) (-668597099/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (179614887/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (469195163/5000000000) := imul_nn (179614887/2000000000) (469195163/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-408106667/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-149931357/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34305766007/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17365461621/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp157 rp158 h1 h2
  have hx13 : (379793/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (381423/131072) := imul_nn (379793/131072) (381423/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5947/2048) (815/131072) (by norm_num) hx13
  have hc13 : (-9733269617/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4851894497/5000000000) := cos_encl2 _ (5947/2048) (isub (-9733269617/10000000000) (-4851894497/5000000000) (imul_py (-2429655811/2500000000) (-9718435367/10000000000) pt210.1 hd13.1 (by norm_num)) (imul_px (-14646373/10000000000) (14646373/10000000000) pt210.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (286877583/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (483185231/2000000000) := sin_encl2 _ (5947/2048) (iadd (286877583/1250000000) (483185231/2000000000) (imul_nn (2355450641/10000000000) (1177748089/5000000000) pt210.2 hd13.1 (by norm_num)) (imul_nx (-60429977/10000000000) (60429977/10000000000) pt210.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2672612243/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-105518049/400000000) := imul_px (-2672612243/10000000000) (-105518049/400000000) hp13 hc13 (by norm_num)
  have hi13 : (124779147/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (663377681/10000000000) := imul_nn (124779147/2000000000) (663377681/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4305038911/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3837402081/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17464830871/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35394300923/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp159 rp160 h1 h2
  have hx14 : (1562865/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1569551/524288) := imul_nn (1562865/524288) (1569551/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3059/1024) (3343/524288) (by norm_num) hx14
  have hc14 : (-989101087/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9871212343/10000000000) := cos_encl2 _ (3059/1024) (isub (-989101087/1000000000) (-9871212343/10000000000) (imul_py (-4940606021/5000000000) (-9881011171/10000000000) pt211.1 hd14.1 (by norm_num)) (imul_px (-2449707/2500000000) (2449707/2500000000) pt211.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1473729143/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (399942717/2500000000) := sin_encl2 _ (3059/1024) (iadd (1473729143/10000000000) (399942717/2500000000) (imul_nn (307346877/2000000000) (768382813/5000000000) pt211.2 hd14.1 (by norm_num)) (imul_nx (-31502621/5000000000) (31502621/5000000000) pt211.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2616374219/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-40380539/156250000) := imul_px (-2616374219/10000000000) (-40380539/156250000) hp14 hc14 (by norm_num)
  have hi14 : (77166581/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (423172041/10000000000) := imul_nn (77166581/2000000000) (423172041/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-692141313/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6421756577/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35315494647/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8954368241/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp161 rp162 h1 h2
  have hx15 : (200469/65536) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (201323/65536) := imul_nn (200469/65536) (201323/65536) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3139/1024) (427/65536) (by norm_num) hx15
  have hc15 : (-2493991909/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9965840781/10000000000) := cos_encl2 _ (3139/1024) (isub (-2493991909/2500000000) (-9965840781/10000000000) (imul_py (-9971010031/10000000000) (-4985399193/5000000000) pt212.1 hd15.1 (by norm_num)) (imul_px (-991521/2000000000) (991521/2000000000) pt212.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (347955617/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (412929839/5000000000) := sin_encl2 _ (3139/1024) (iadd (347955617/5000000000) (412929839/5000000000) (imul_nn (38043869/500000000) (190223383/2500000000) pt212.2 hd15.1 (by norm_num)) (imul_nx (-32483073/5000000000) (32483073/5000000000) pt212.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2548681533/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-15745623/62500000) := imul_px (-2548681533/10000000000) (-15745623/62500000) hp15 hc15 (by norm_num)
  have hi15 : (17592183/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (52748099/2500000000) := imul_nn (17592183/1000000000) (52748099/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-9470094663/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8941056257/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35491416477/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (450355817/125000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp163 rp164 h1 h2
  have hx16 : (1642153/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1648983/524288) := imul_nn (1642153/524288) (1648983/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1607/512) (3415/524288) (by norm_num) hx16
  have hc16 : (-5000073797/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9999554963/10000000000) := cos_encl2 _ (1607/512) (isub (-5000073797/5000000000) (-9999554963/10000000000) (imul_py (-4999978673/5000000000) (-9999745211/10000000000) pt213.1 hd16.1 (by norm_num)) (imul_px (-23781/1250000000) (23781/1250000000) pt213.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-17964277/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (94343423/10000000000) := sin_encl2 _ (1607/512) (iadd (-17964277/5000000000) (94343423/10000000000) (imul_nn (7301781/2500000000) (5841549/2000000000) pt213.2 hd16.1 (by norm_num)) (imul_nx (-32567839/5000000000) (32567839/5000000000) pt213.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-494621663/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1223159831/5000000000) := imul_px (-494621663/2000000000) (-1223159831/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-888539/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (23331807/10000000000) := imul_px (-888539/1000000000) (23331807/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5971601489/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11387375919/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35482531087/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (36051797167/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp165 rp166 h1 h2
  have hx17 : (419515/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (421317/131072) := imul_nn (419515/131072) (421317/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6569/2048) (901/131072) (by norm_num) hx17
  have hc17 : (-9982804693/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2493377941/2500000000) := cos_encl2 _ (6569/2048) (isub (-9982804693/10000000000) (-2493377941/2500000000) (imul_py (-1995655221/2000000000) (-311813761/312500000) pt214.1 hd17.1 (by norm_num)) (imul_nx (-1132147/2500000000) (1132147/2500000000) pt214.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-29095313/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-590184233/10000000000) := sin_encl2 _ (6569/2048) (iadd (-29095313/400000000) (-590184233/10000000000) (imul_py (-41174457/625000000) (-329387873/5000000000) pt214.2 hd17.1 (by norm_num)) (imul_nx (-68591513/10000000000) (68591513/10000000000) pt214.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-149658699/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2365976989/10000000000) := imul_px (-149658699/625000000) (-2365976989/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-174474683/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-28001417/2000000000) := imul_px (-174474683/10000000000) (-28001417/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7168871081/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3438338227/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (8827014101/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (17955895041/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp167 rp168 h1 h2
  have hx18 : (3423789/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3438035/1048576) := imul_nn (3423789/1048576) (3438035/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6701/2048) (7123/1048576) (by norm_num) hx18
  have hc18 : (-9923957281/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-619129073/625000000) := cos_encl2 _ (6701/2048) (isub (-9923957281/10000000000) (-619129073/625000000) (imul_py (-9915125609/10000000000) (-247872421/250000000) pt215.1 hd18.1 (by norm_num)) (imul_nx (-1103959/1250000000) (1103959/1250000000) pt215.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1367462963/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1232725629/10000000000) := sin_encl2 _ (6701/2048) (iadd (-1367462963/10000000000) (-1232725629/10000000000) (imul_py (-260021859/2000000000) (-1300079297/10000000000) pt215.2 hd18.1 (by norm_num)) (imul_nx (-16838417/2500000000) (16838417/2500000000) pt215.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2312839651/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1141373683/5000000000) := imul_px (-2312839651/10000000000) (-1141373683/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-63739141/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-284068511/10000000000) := imul_px (-63739141/2000000000) (-284068511/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-16650581813/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8018050137/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (34989360699/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (35627721571/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp169 rp170 h1 h2
  have hx19 : (3487477/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3502347/1048576) := imul_nn (3487477/1048576) (3502347/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3413/1024) (7435/1048576) (by norm_num) hx19
  have hc19 : (-245771239/250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9803623381/10000000000) := cos_encl2 _ (3413/1024) (isub (-245771239/250000000) (-9803623381/10000000000) (imul_py (-4908679933/5000000000) (-392684523/400000000) pt216.1 hd19.1 (by norm_num)) (imul_nx (-6744847/5000000000) (6744847/5000000000) pt216.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1972094639/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-366565097/2000000000) := sin_encl2 _ (3413/1024) (iadd (-1972094639/10000000000) (-366565097/2000000000) (imul_py (-76099359/400000000) (-1902436149/10000000000) pt216.2 hd19.1 (by norm_num)) (imul_nx (-8701333/1250000000) (8701333/1250000000) pt216.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-557390333/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-219795727/1000000000) := imul_px (-557390333/2500000000) (-219795727/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-8945119/200000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-102729163/2500000000) := imul_px (-8945119/200000000) (-102729163/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-3776028629/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2279257193/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (34542104749/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (35216804919/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp171 rp172 h1 h2
  have hx20 : (3548321/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3563359/1048576) := imul_nn (3548321/1048576) (3563359/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6945/2048) (7519/1048576) (by norm_num) hx20
  have hc20 : (-4854008161/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-386894109/400000000) := cos_encl2 _ (6945/2048) (isub (-4854008161/5000000000) (-386894109/400000000) (imul_py (-969030909/1000000000) (-9690059957/10000000000) pt217.1 hd20.1 (by norm_num)) (imul_nx (-553351/312500000) (553351/312500000) pt217.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-253888069/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-599961261/2500000000) := sin_encl2 _ (6945/2048) (iadd (-253888069/1000000000) (-599961261/2500000000) (imul_py (-2469394611/10000000000) (-2469331123/10000000000) pt217.2 hd20.1 (by norm_num)) (imul_nx (-69486079/10000000000) (69486079/10000000000) pt217.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1072762787/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2112771617/10000000000) := imul_px (-1072762787/5000000000) (-2112771617/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-561106747/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-524207981/10000000000) := imul_px (-561106747/10000000000) (-524207981/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21025668719/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20346829161/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (16990499001/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (17346298469/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp173 rp174 h1 h2
  have hx21 : (1802999/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1810697/524288) := imul_nn (1802999/524288) (1810697/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3529/1024) (3849/524288) (by norm_num) hx21
  have hc21 : (-597587823/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-37176169/39062500) := cos_encl2 _ (3529/1024) (isub (-597587823/625000000) (-37176169/39062500) (imul_py (-38157523/40000000) (-4769561841/5000000000) pt218.1 hd21.1 (by norm_num)) (imul_nx (-11012209/5000000000) (11012209/5000000000) pt218.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1535034043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-732480677/2500000000) := sin_encl2 _ (3529/1024) (iadd (-1535034043/5000000000) (-732480677/2500000000) (imul_py (-150001791/500000000) (-1499977487/5000000000) pt218.2 hd21.1 (by norm_num)) (imul_nx (-35016133/5000000000) (35016133/5000000000) pt218.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-412360879/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-2027985091/10000000000) := imul_px (-412360879/2000000000) (-2027985091/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-662024019/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-124866609/2000000000) := imul_px (-662024019/10000000000) (-124866609/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-11543736557/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5593703563/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (33318973983/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (34068263893/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp175 rp176 h1 h2
  have hx22 : (3661255/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3676729/1048576) := imul_nn (3661255/1048576) (3676729/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3583/1024) (7737/1048576) (by norm_num) hx22
  have hc22 : (-187876067/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4670958843/5000000000) := cos_encl2 _ (3583/1024) (isub (-187876067/200000000) (-4670958843/5000000000) (imul_py (-374719521/400000000) (-9367733011/10000000000) pt219.1 hd22.1 (by norm_num)) (imul_nx (-1032613/400000000) (1032613/400000000) pt219.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1783903977/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1714733923/5000000000) := sin_encl2 _ (3583/1024) (iadd (-1783903977/5000000000) (-1714733923/5000000000) (imul_py (-3498685521/10000000000) (-3498590279/10000000000) pt219.2 hd22.1 (by norm_num)) (imul_nx (-69122433/10000000000) (69122433/10000000000) pt219.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1978730459/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-972090667/5000000000) := imul_px (-1978730459/10000000000) (-972090667/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-375765279/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-142743869/2000000000) := imul_px (-375765279/5000000000) (-142743869/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25066203573/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12159497793/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (1302697737/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (8338636137/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp177 rp178 h1 h2
  have hx23 : (3713853/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3729603/1048576) := imul_nn (3713853/1048576) (3729603/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7269/2048) (7875/1048576) (by norm_num) hx23
  have hc23 : (-2302509309/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4575109729/5000000000) := cos_encl2 _ (7269/2048) (isub (-2302509309/2500000000) (-4575109729/5000000000) (imul_py (-2295064449/2500000000) (-4589999449/5000000000) pt220.1 hd23.1 (by norm_num)) (imul_nx (-372243/125000000) (372243/125000000) pt220.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-403415247/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-389614977/1000000000) := sin_encl2 _ (7269/2048) (iadd (-403415247/1000000000) (-389614977/1000000000) (imul_py (-3965207033/10000000000) (-3965095207/10000000000) pt220.2 hd23.1 (by norm_num)) (imul_nx (-68945437/10000000000) (68945437/10000000000) pt220.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-118565557/625000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1861781987/10000000000) := imul_px (-118565557/625000000) (-1861781987/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-830939589/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-792743987/10000000000) := imul_px (-830939589/10000000000) (-792743987/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-5392650497/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26180777573/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (7934125959/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (32561800561/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp179 rp180 h1 h2
  have hx24 : (3764605/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3780227/1048576) := imul_nn (3764605/1048576) (3780227/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (921/256) (7811/1048576) (by norm_num) hx24
  have hc24 : (-1802147691/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4472437323/5000000000) := cos_encl2 _ (921/256) (isub (-1802147691/2000000000) (-4472437323/5000000000) (imul_py (-8977931097/10000000000) (-2244420501/2500000000) pt221.1 hd24.1 (by norm_num)) (imul_nx (-16403679/5000000000) (16403679/5000000000) pt221.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-13972039/31250000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4337174371/10000000000) := sin_encl2 _ (921/256) (iadd (-13972039/31250000) (-4337174371/10000000000) (imul_py (-4404174523/10000000000) (-550506541/1250000000) pt221.2 hd24.1 (by norm_num)) (imul_nx (-66877957/10000000000) (66877957/10000000000) pt221.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1816618181/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1781088377/10000000000) := imul_px (-1816618181/10000000000) (-1781088377/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-901390631/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-863610857/10000000000) := imul_px (-901390631/10000000000) (-863610857/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14389935333/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-559237319/200000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (6167022641/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (3962273713/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp181 rp182 h1 h2
  have hx25 : (3812961/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3829151/1048576) := imul_nn (3812961/1048576) (3829151/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7463/2048) (8095/1048576) (by norm_num) hx25
  have hc25 : (-4400614683/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8726613169/10000000000) := cos_encl2 _ (7463/2048) (isub (-4400614683/5000000000) (-8726613169/10000000000) (imul_py (-8764051849/10000000000) (-4381895343/5000000000) pt222.1 hd25.1 (by norm_num)) (imul_nx (-37177517/10000000000) (37177517/10000000000) pt222.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-610425367/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4747942579/10000000000) := sin_encl2 _ (7463/2048) (iadd (-610425367/1250000000) (-4747942579/10000000000) (imul_py (-4815744511/10000000000) (-1203900251/2500000000) pt222.2 hd25.1 (by norm_num)) (imul_nx (-2706337/400000000) (2706337/400000000) pt222.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-434563171/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-850989093/5000000000) := imul_px (-434563171/2500000000) (-850989093/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-241119391/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-926005833/10000000000) := imul_px (-241119391/2500000000) (-926005833/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-610362467/200000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-3707980517/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (29870635641/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (30772183871/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp183 rp184 h1 h2
  have hx26 : (3859421/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3875875/1048576) := imul_nn (3859421/1048576) (3875875/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3777/1024) (8227/1048576) (by norm_num) hx26
  have hc26 : (-8582291993/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4250213769/5000000000) := cos_encl2 _ (3777/1024) (isub (-8582291993/10000000000) (-4250213769/5000000000) (imul_py (-1708298243/2000000000) (-2135307079/2500000000) pt223.1 hd26.1 (by norm_num)) (imul_nx (-20400389/5000000000) (20400389/5000000000) pt223.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-263364851/500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-160409561/312500000) := sin_encl2 _ (3777/1024) (iadd (-263364851/500000000) (-160409561/312500000) (imul_py (-1300070379/2500000000) (-325007591/625000000) pt223.2 hd26.1 (by norm_num)) (imul_nx (-4188469/625000000) (4188469/625000000) pt223.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1661841717/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1625171951/10000000000) := imul_px (-1661841717/10000000000) (-1625171951/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-203987791/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-981383557/10000000000) := imul_px (-203987791/2000000000) (-981383557/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32179965067/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31289016087/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (14425348343/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (14895400157/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp185 rp186 h1 h2
  have hx27 : (3904057/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3920327/1048576) := imul_nn (3904057/1048576) (3920327/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7641/2048) (8135/1048576) (by norm_num) hx27
  have hc27 : (-4178031877/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-516848063/625000000) := cos_encl2 _ (7641/2048) (isub (-4178031877/5000000000) (-516848063/625000000) (imul_py (-2078235367/2500000000) (-4156345647/5000000000) pt224.1 hd27.1 (by norm_num)) (imul_nx (-21561143/5000000000) (21561143/5000000000) pt224.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-5622820431/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5493667217/10000000000) := sin_encl2 _ (7641/2048) (iadd (-5622820431/10000000000) (-5493667217/10000000000) (imul_py (-2779163731/5000000000) (-2779080093/5000000000) pt224.2 hd27.1 (by norm_num)) (imul_nx (-64492969/10000000000) (64492969/10000000000) pt224.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-158755547/1000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1551022799/10000000000) := imul_px (-158755547/1000000000) (-1551022799/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1068270851/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-206076111/2000000000) := imul_px (-1068270851/10000000000) (-206076111/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33767520537/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16420019443/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (5556485167/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (28760419759/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp187 rp188 h1 h2
  have hx28 : (1973407/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1981793/524288) := imul_nn (1973407/524288) (1981793/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7725/2048) (4193/524288) (by norm_num) hx28
  have hc28 : (-63477947/78125000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2007658979/2500000000) := cos_encl2 _ (7725/2048) (isub (-63477947/78125000) (-2007658979/2500000000) (imul_py (-1615607147/2000000000) (-8077777397/10000000000) pt225.1 hd28.1 (by norm_num)) (imul_nx (-47141481/10000000000) (47141481/10000000000) pt225.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1489780469/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-5829724977/10000000000) := sin_encl2 _ (7725/2048) (iadd (-1489780469/2500000000) (-5829724977/10000000000) (imul_py (-5894517681/10000000000) (-1473582293/2500000000) pt225.2 hd28.1 (by norm_num)) (imul_nx (-12920839/2000000000) (12920839/2000000000) pt225.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-378914507/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1478647589/10000000000) := imul_px (-378914507/2500000000) (-1478647589/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-555802703/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-268350753/2500000000) := imul_px (-555802703/5000000000) (-268350753/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (-7056635713/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-1372747459/400000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (26670820429/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (27687016747/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp189 rp190 h1 h2
  have hx29 : (1994387/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2002797/524288) := imul_nn (1994387/524288) (2002797/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7807/2048) (4205/524288) (by norm_num) hx29
  have hc29 : (-3942722771/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3892764853/5000000000) := cos_encl2 _ (7807/2048) (isub (-3942722771/5000000000) (-3892764853/5000000000) (imul_py (-1567122727/2000000000) (-7835361613/10000000000) pt226.1 hd29.1 (by norm_num)) (imul_nx (-49831907/10000000000) (49831907/10000000000) pt226.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-6275988813/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-768762431/1250000000) := sin_encl2 _ (7807/2048) (iadd (-6275988813/10000000000) (-768762431/1250000000) (imul_py (-6213144049/10000000000) (-1553236053/2500000000) pt226.2 hd29.1 (by norm_num)) (imul_nx (-15711191/2500000000) (15711191/2500000000) pt226.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-722578719/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-140819843/1000000000) := imul_px (-722578719/5000000000) (-140819843/1000000000) hp29 hc29 (by norm_num)
  have hi29 : (-115019397/1000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-556195963/5000000000) := imul_px (-115019397/1000000000) (-556195963/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36728336003/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-7145376981/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (25520626459/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (26574624821/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp191 rp192 h1 h2
  have hx30 : (4028589/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4045651/1048576) := imul_nn (4028589/1048576) (4045651/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7885/2048) (8531/1048576) (by norm_num) hx30
  have hc30 : (-1529258949/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7540164307/10000000000) := cos_encl2 _ (7885/2048) (isub (-1529258949/2000000000) (-7540164307/10000000000) (imul_py (-379667759/500000000) (-14830281/19531250) pt227.1 hd30.1 (by norm_num)) (imul_nx (-10587913/2000000000) (10587913/2000000000) pt227.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-6568770927/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6444999601/10000000000) := sin_encl2 _ (7885/2048) (iadd (-6568770927/10000000000) (-6444999601/10000000000) (imul_py (-6506992941/10000000000) (-6506777587/10000000000) pt227.2 hd30.1 (by norm_num)) (imul_nx (-30888993/5000000000) (30888993/5000000000) pt227.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1377592359/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-134054009/1000000000) := imul_px (-1377592359/10000000000) (-134054009/1000000000) hp30 hc30 (by norm_num)
  have hi30 : (-118346061/1000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1145834493/10000000000) := imul_px (-118346061/1000000000) (-1145834493/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-19052964181/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-7413484999/2000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (24337165849/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3178598791/1250000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp193 rp194 h1 h2
  have hx31 : (2033705/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2042327/524288) := imul_nn (2033705/524288) (2042327/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (7961/2048) (4311/524288) (by norm_num) hx31
  have hc31 : (-7402496229/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7290680071/10000000000) := cos_encl2 _ (7961/2048) (isub (-7402496229/10000000000) (-7290680071/10000000000) (imul_py (-734671233/1000000000) (-734646397/1000000000) pt228.1 hd31.1 (by norm_num)) (imul_nx (-55783899/10000000000) (55783899/10000000000) pt228.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-6844641971/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3361797383/5000000000) := sin_encl2 _ (7961/2048) (iadd (-6844641971/10000000000) (-3361797383/5000000000) (imul_py (-6784233041/10000000000) (-424000231/625000000) pt228.2 hd31.1 (by norm_num)) (imul_nx (-6040893/1000000000) (6040893/1000000000) pt228.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-163976671/1250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-254956193/2000000000) := imul_px (-163976671/1250000000) (-254956193/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1212954733/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1175625667/10000000000) := imul_px (-1212954733/10000000000) (-1175625667/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-3941774173/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-958555149/250000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (5781052779/2500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (24253164661/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp195 rp196 h1 h2
  have hx32 : (4105383/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4122457/1048576) := imul_nn (4105383/1048576) (4122457/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8035/2048) (8537/1048576) (by norm_num) hx32
  have hc32 : (-1788548891/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1759810761/2500000000) := cos_encl2 _ (8035/2048) (isub (-1788548891/2500000000) (-1759810761/2500000000) (imul_py (-7096836907/10000000000) (-7096601701/10000000000) pt229.1 hd32.1 (by norm_num)) (imul_nx (-57358657/10000000000) (57358657/10000000000) pt229.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-3551491743/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1397438389/2000000000) := sin_encl2 _ (8035/2048) (iadd (-3551491743/5000000000) (-1397438389/2000000000) (imul_py (-7045204463/10000000000) (-880621371/1250000000) pt229.2 hd32.1 (by norm_num)) (imul_nx (-57779023/10000000000) (57779023/10000000000) pt229.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1247689801/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1211132389/10000000000) := imul_px (-1247689801/10000000000) (-1211132389/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-309689607/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1202176771/10000000000) := imul_px (-309689607/2500000000) (-1202176771/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40665431531/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-39553338349/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (1367840793/625000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (2305098789/1000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp197 rp198 h1 h2
  have hx33 : (4141523/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4159021/1048576) := imul_nn (4141523/1048576) (4159021/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4053/1024) (8749/1048576) (by norm_num) hx33
  have hc33 : (-3454589369/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-848417509/1250000000) := cos_encl2 _ (4053/1024) (isub (-3454589369/5000000000) (-848417509/1250000000) (imul_py (-6848378597/10000000000) (-6848140213/10000000000) pt230.1 hd33.1 (by norm_num)) (imul_nx (-60800141/10000000000) (60800141/10000000000) pt230.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-3672047809/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-361478019/500000000) := sin_encl2 _ (4053/1024) (iadd (-3672047809/5000000000) (-361478019/500000000) (imul_py (-910869353/1250000000) (-3643350587/5000000000) pt230.2 hd33.1 (by norm_num)) (imul_nx (-28570397/5000000000) (28570397/5000000000) pt230.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-237283849/2000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-574842517/5000000000) := imul_px (-237283849/2000000000) (-574842517/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1261101603/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-612295633/5000000000) := imul_px (-1261101603/10000000000) (-612295633/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-5231481347/1250000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-40703023383/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (4124870217/2000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1364149789/625000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp247 rp248 h1 h2
  have hx34 : (1044299/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1048757/262144) := imul_nn (1044299/262144) (1048757/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (511/128) (2229/262144) (by norm_num) hx34
  have hc34 : (-1664818943/2500000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-6531208457/10000000000) := cos_encl2 _ (511/128) (isub (-1664818943/2500000000) (-6531208457/10000000000) (imul_py (-6595361327/10000000000) (-3297561451/5000000000) pt231.1 hd34.1 (by norm_num)) (imul_nx (-12782889/2000000000) (12782889/2000000000) pt231.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7395321/9765625) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-3730188391/5000000000) := sin_encl2 _ (511/128) (iadd (-7395321/9765625) (-3730188391/5000000000) (imul_py (-7516728609/10000000000) (-7516456877/10000000000) pt231.2 hd34.1 (by norm_num)) (imul_nx (-11216019/2000000000) (11216019/2000000000) pt231.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-1126433531/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-54482743/500000000) := imul_px (-1126433531/10000000000) (-54482743/500000000) hp34 hc34 (by norm_num)
  have hi34 : (-1280959963/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1244675603/10000000000) := imul_px (-1280959963/10000000000) (-1244675603/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42978284307/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41792678243/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (9671695561/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (20581721021/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp249 rp250 h1 h2
  have hx35 : (2105767/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2114649/524288) := imul_nn (2105767/524288) (2114649/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8243/2048) (4441/524288) (by norm_num) hx35
  have hc35 : (-6411431499/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1570068971/2500000000) := cos_encl2 _ (8243/2048) (isub (-6411431499/10000000000) (-1570068971/2500000000) (imul_py (-6345967523/10000000000) (-317286993/500000000) pt232.1 hd35.1 (by norm_num)) (imul_nx (-8182997/1250000000) (8182997/1250000000) pt232.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-972773501/1250000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1534880653/2000000000) := sin_encl2 _ (8243/2048) (iadd (-972773501/1250000000) (-1534880653/2000000000) (imul_py (-3864217133/5000000000) (-7728157007/10000000000) pt232.2 hd35.1 (by norm_num)) (imul_nx (-26876871/5000000000) (26876871/5000000000) pt232.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-267195939/2500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-103247911/1000000000) := imul_px (-267195939/2500000000) (-103247911/1000000000) hp35 hc35 (by norm_num)
  have hi35 : (-259457693/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1261674041/10000000000) := imul_px (-259457693/2000000000) (-1261674041/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-44047068063/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-42825157353/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (18046102657/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (966002349/500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have e1 := imul_nx (10539003567/5000000000) (5462868793/2500000000) hM hS35 (by norm_num)
  have e2 := imul_nn (4077291319/2000000000) (21916178293/10000000000) hT hI35 (by norm_num)
  have e3 := icmul (-1870371573/500000000) (-722735377/200000000) (((35:ℕ)):ℝ) (by positivity) hr35 (by norm_num)
  have hPR : (4057032269/10000000000) ≤ PRe 35 σ t ∧ PRe 35 σ t ≤ (1526176923/2000000000) := iadd (4057032269/10000000000) (1526176923/2000000000) (iadd (41464463729/10000000000) (8753530693/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-24982946417/5000000000) (-48379044947/10000000000) hT hS35 (by norm_num)
  have f2 := imul_py (-9584554557/10000000000) (-8882066151/10000000000) hM hI35 (by norm_num)
  have f3 := icmul (-1816203851/400000000) (-8831718287/2000000000) (((35:ℕ)):ℝ) (by positivity) hi35 (by norm_num)
  have hPI : (192172797/625000000) ≤ PIm 35 σ t ∧ PIm 35 σ t ≤ (1322121177/2000000000) := isub (192172797/625000000) (1322121177/2000000000) (isub (-41083826683/10000000000) (-3879449039/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4057032269/10000000000)^2 ≤ PRe 35 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (192172797/625000000)^2 ≤ PIm 35 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 35 σ t (129/256) (65/128) (363/320) (2796757/16777216) (4057032269/10000000000) (192172797/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp35.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨23, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp251 rp252 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2485615433/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (200097959/400000000) := imul_nn (2485615433/5000000000) (200097959/400000000) hp2 hc2 (by norm_num)
  have hi2 : (2465005677/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4961265329/10000000000) := imul_nn (2465005677/5000000000) (4961265329/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7485615433/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (600097959/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2465005677/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4961265329/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp253 rp254 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1845353581/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (941840047/5000000000) := imul_nn (1845353581/10000000000) (941840047/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2691100521/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5415864359/10000000000) := imul_nn (2691100521/5000000000) (5415864359/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16816584447/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16886129069/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2578053099/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1297141211/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp255 rp256 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (21648163/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (55472667/10000000000) := imul_nn (21648163/10000000000) (55472667/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4919117041/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4946122663/10000000000) := imul_nn (4919117041/10000000000) (4946122663/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1683823261/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2117700217/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15231329437/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15323252351/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp257 rp258 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-13523433/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-260603479/2500000000) := imul_px (-13523433/125000000) (-260603479/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4254856843/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2144949339/5000000000) := imul_nn (4254856843/10000000000) (2144949339/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1575635797/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (794959391/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (487154657/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19613151029/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp259 rp260 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-220474841/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-430144659/2500000000) := imul_px (-220474841/1250000000) (-430144659/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3593544097/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (908455433/2500000000) := imul_nn (3593544097/10000000000) (908455433/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (6996279621/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (443081537/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23079730377/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23246972761/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp261 rp262 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2186413547/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2141636567/10000000000) := imul_px (-2186413547/10000000000) (-2141636567/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (598017913/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (379169229/1250000000) := imul_nn (598017913/2000000000) (379169229/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (2361229139/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12036972617/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13034909971/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26280326593/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp263 rp264 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-244227929/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-239839069/1000000000) := imul_px (-244227929/1000000000) (-239839069/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (614253803/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2500808543/10000000000) := imul_nn (614253803/2500000000) (2500808543/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1872773281/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9638581927/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14263417577/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (899410473/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp265 rp266 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-647448721/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2546895617/10000000000) := imul_px (-647448721/2500000000) (-2546895617/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (248768577/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2034021547/10000000000) := imul_nn (248768577/1250000000) (2034021547/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6774071521/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (709168631/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3051698377/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30815156683/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp267 rp268 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1331687419/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2621909279/10000000000) := imul_px (-1331687419/5000000000) (-2621909279/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (395896763/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1627114249/10000000000) := imul_nn (395896763/2500000000) (1627114249/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4110696683/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4469777031/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16050285411/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8110567733/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp269 rp270 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-209879/781250) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1323525799/5000000000) := imul_px (-209879/781250) (-1323525799/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (245865419/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1271717227/10000000000) := imul_nn (245865419/2000000000) (1271717227/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1424245483/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1822725433/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33329897917/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33713988159/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp271 rp272 h1 h2
  have hx12 : (2931159/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2943529/1048576) := imul_nn (2931159/1048576) (2943529/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5737/2048) (6185/1048576) (by norm_num) hx12
  have hc12 : (-1889231443/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1881323197/2000000000) := cos_encl2 _ (5737/2048) (isub (-1889231443/2000000000) (-1881323197/2000000000) (imul_py (-589154287/625000000) (-294572019/312500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19688623/10000000000) (19688623/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (656451427/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (678703759/2000000000) := sin_encl2 _ (5737/2048) (iadd (656451427/2000000000) (678703759/2000000000) (imul_nn (3337858931/10000000000) (3337916999/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-13900449/2500000000) (13900449/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2674444793/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1318760361/5000000000) := imul_px (-2674444793/10000000000) (-1318760361/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (920311961/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (6004941/62500000) := imul_nn (920311961/10000000000) (6004941/62500000) hp12 hs12 (by norm_num)
  have hS12 : (-125019931/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-814795289/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17125104939/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34674778719/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp273 rp274 h1 h2
  have hx13 : (3025737/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3038391/1048576) := imul_nn (3025737/1048576) (3038391/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2961/1024) (6327/1048576) (by norm_num) hx13
  have hc13 : (-9704073839/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1934808459/2000000000) := cos_encl2 _ (2961/1024) (isub (-9704073839/10000000000) (-1934808459/2000000000) (imul_py (-4844573129/5000000000) (-2422242469/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-14927581/10000000000) (14927581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2415444921/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (633104147/2500000000) := sin_encl2 _ (2961/1024) (iadd (2415444921/10000000000) (633104147/2500000000) (imul_nn (618477059/2500000000) (2473953273/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11692663/2000000000) (11692663/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2638031553/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2603646421/10000000000) := imul_px (-2638031553/10000000000) (-2603646421/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (650086523/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (68843199/1000000000) := imul_nn (650086523/10000000000) (68843199/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3888230863/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-341844171/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34900296401/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35363210709/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp275 rp276 h1 h2
  have hx14 : (3113101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3126131/1048576) := imul_nn (3113101/1048576) (3126131/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6093/2048) (6515/1048576) (by norm_num) hx14
  have hc14 : (-1974402777/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2462807423/2500000000) := cos_encl2 _ (6093/2048) (isub (-1974402777/2000000000) (-2462807423/2500000000) (imul_py (-2465429241/2500000000) (-9861526613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10296921/10000000000) (10296921/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (199495463/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (859270551/5000000000) := sin_encl2 _ (6093/2048) (iadd (199495463/1250000000) (859270551/5000000000) (imul_nn (207154551/1250000000) (828634199/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-478693/78125000) (478693/78125000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2584567289/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-638167913/2500000000) := imul_px (-2584567289/10000000000) (-638167913/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (413549519/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (56240869/1250000000) := imul_nn (413549519/10000000000) (56240869/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-809099769/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2985556681/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (220711537/62500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35813137661/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp277 rp278 h1 h2
  have hx15 : (3194191/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3207857/1048576) := imul_nn (3194191/1048576) (3207857/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1563/512) (6833/1048576) (by norm_num) hx15
  have hc15 : (-9966329797/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4977276361/5000000000) := cos_encl2 _ (1563/512) (isub (-9966329797/10000000000) (-4977276361/5000000000) (imul_py (-4980273501/5000000000) (-9960335517/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1156559/2000000000) (1156559/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (205621897/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (952321377/10000000000) := sin_encl2 _ (1563/512) (iadd (205621897/2500000000) (952321377/10000000000) (imul_nn (887395061/10000000000) (55463369/625000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64907473/10000000000) (64907473/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2519426271/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2489966663/10000000000) := imul_px (-2519426271/10000000000) (-2489966663/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (205731661/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (24074093/1000000000) := imul_nn (205731661/10000000000) (24074093/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8992224423/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-338443201/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35519577581/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (36053878591/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp279 rp280 h1 h2
  have hx16 : (3270317/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3284307/1048576) := imul_nn (3270317/1048576) (3284307/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6401/2048) (6995/1048576) (by norm_num) hx16
  have hc16 : (-9999777543/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2499351631/2500000000) := cos_encl2 _ (6401/2048) (isub (-9999777543/10000000000) (-2499351631/2500000000) (imul_py (-4999351637/5000000000) (-9998480793/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1074269/10000000000) (1074269/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (94332309/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7116801/312500000) := sin_encl2 _ (6401/2048) (iadd (94332309/10000000000) (7116801/312500000) (imul_nn (80516589/5000000000) (161036763/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66700869/10000000000) (66700869/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-305797137/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1209723947/5000000000) := imul_px (-305797137/1250000000) (-1209723947/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (22829131/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (55714453/10000000000) := imul_nn (22829131/10000000000) (55714453/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11438601519/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-10880527919/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4442800839/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (9027398261/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp281 rp282 h1 h2
  have hx17 : (3341863/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3356121/1048576) := imul_nn (3341863/1048576) (3356121/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6541/2048) (7129/1048576) (by norm_num) hx17
  have hc17 : (-156092207/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9982568311/10000000000) := cos_encl2 _ (6541/2048) (isub (-156092207/156250000) (-9982568311/10000000000) (imul_py (-499317509/500000000) (-9986119379/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-887767/2500000000) (887767/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-590206889/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-227202767/5000000000) := sin_encl2 _ (6541/2048) (iadd (-590206889/10000000000) (-227202767/5000000000) (imul_py (-65289031/1250000000) (-20892007/400000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-67894641/10000000000) (67894641/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-118493399/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2342061137/10000000000) := imul_px (-118493399/500000000) (-2342061137/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-140012637/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-53305197/5000000000) := imul_px (-140012637/10000000000) (-53305197/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-13808469499/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-103301477/78125000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1416095763/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (720059653/200000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp283 rp284 h1 h2
  have hx18 : (3409323/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3423829/1048576) := imul_nn (3409323/1048576) (3423829/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6673/2048) (7253/1048576) (by norm_num) hx18
  have hc18 : (-9940027721/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4961840673/5000000000) := cos_encl2 _ (6673/2048) (isub (-9940027721/10000000000) (-4961840673/5000000000) (imul_py (-9931973333/10000000000) (-4965867867/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2013597/2500000000) (2013597/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1233133111/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1095706337/10000000000) := sin_encl2 _ (6673/2048) (iadd (-1233133111/10000000000) (-1095706337/10000000000) (imul_py (-1164433653/10000000000) (-232881159/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34349729/5000000000) (34349729/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1145288319/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2261132877/10000000000) := imul_px (-1145288319/5000000000) (-2261132877/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-284162779/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-249659127/10000000000) := imul_px (-284162779/10000000000) (-249659127/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-16099046137/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15483721933/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (137180591/39062500) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (35753323523/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp285 rp286 h1 h2
  have hx19 : (3473277/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3487875/1048576) := imul_nn (3473277/1048576) (3487875/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3399/1024) (7299/1048576) (by norm_num) hx19
  have hc19 : (-1231844937/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-393196247/400000000) := cos_encl2 _ (3399/1024) (isub (-1231844937/1250000000) (-393196247/400000000) (imul_py (-4921226031/5000000000) (-9842213609/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-6153717/5000000000) (6153717/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-918300327/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1699533781/10000000000) := sin_encl2 _ (3399/1024) (iadd (-918300327/5000000000) (-1699533781/10000000000) (imul_py (-442022159/2500000000) (-1768045799/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-34256009/5000000000) (34256009/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1104712423/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-544661749/2500000000) := imul_px (-1104712423/5000000000) (-544661749/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-411763587/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-376675433/10000000000) := imul_px (-411763587/10000000000) (-376675433/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-18308470983/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17662368929/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (34706467709/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3537664809/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp287 rp288 h1 h2
  have hx20 : (3533909/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3549099/1048576) := imul_nn (3533909/1048576) (3549099/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6917/2048) (7595/1048576) (by norm_num) hx20
  have hc20 : (-9740088613/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9705983631/10000000000) := cos_encl2 _ (6917/2048) (isub (-9740088613/10000000000) (-9705983631/10000000000) (imul_py (-194463273/200000000) (-4861454297/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-16924963/10000000000) (16924963/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2407109653/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-566548891/2500000000) := sin_encl2 _ (6917/2048) (iadd (-2407109653/10000000000) (-566548891/2500000000) (imul_py (-2336683257/10000000000) (-58415549/250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-17606599/2500000000) (17606599/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-531892587/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2095452481/10000000000) := imul_px (-531892587/2500000000) (-2095452481/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-525795537/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-244627711/5000000000) := imul_px (-525795537/10000000000) (-244627711/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20436041331/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1975782141/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (8545168043/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (8721848167/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp289 rp290 h1 h2
  have hx21 : (1795633/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1803215/524288) := imul_nn (1795633/524288) (1803215/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7029/2048) (3791/524288) (by norm_num) hx21
  have hc21 : (-480080881/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9559939817/10000000000) := cos_encl2 _ (7029/2048) (isub (-480080881/500000000) (-9559939817/10000000000) (imul_py (-9580903951/10000000000) (-4790326743/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-20713669/10000000000) (20713669/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2933937653/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1397654177/5000000000) := sin_encl2 _ (7029/2048) (iadd (-2933937653/10000000000) (-1397654177/5000000000) (imul_py (-89520639/312500000) (-2864585559/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-13855441/2000000000) (13855441/2000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-40919957/200000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1006515593/5000000000) := imul_px (-40919957/200000000) (-1006515593/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-31259473/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-294303259/5000000000) := imul_px (-31259473/500000000) (-294303259/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22482039181/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5442713149/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (4194435339/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (685975723/200000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp291 rp292 h1 h2
  have hx22 : (1823171/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1830973/524288) := imul_nn (1823171/524288) (1830973/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7137/2048) (3901/524288) (by norm_num) hx22
  have hc22 : (-9441631751/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9391285849/10000000000) := cos_encl2 _ (7137/2048) (isub (-9441631751/10000000000) (-9391285849/10000000000) (imul_py (-9416589131/10000000000) (-9416328469/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-1252131/500000000) (1252131/500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-858937947/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-659105819/2000000000) := sin_encl2 _ (7137/2048) (iadd (-858937947/2500000000) (-659105819/2000000000) (imul_py (-134627481/400000000) (-1682796929/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-70064763/10000000000) (70064763/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-392987203/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-965499023/5000000000) := imul_px (-392987203/2000000000) (-965499023/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-44689259/625000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-135522661/2000000000) := imul_px (-44689259/625000000) (-135522661/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-6111743799/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-11850925321/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (4105056821/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6724234569/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp293 rp294 h1 h2
  have hx23 : (231159/65536) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (232137/65536) := imul_nn (231159/65536) (232137/65536) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7239/2048) (489/65536) (by norm_num) hx23
  have hc23 : (-9265934931/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4604258851/5000000000) := cos_encl2 _ (7239/2048) (isub (-9265934931/10000000000) (-4604258851/5000000000) (imul_py (-9237354889/10000000000) (-577318609/625000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-14290021/5000000000) (14290021/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-3899234963/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-940319601/2500000000) := sin_encl2 _ (7239/2048) (iadd (-3899234963/10000000000) (-940319601/2500000000) (imul_py (-3830309997/10000000000) (-383020337/1000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-34462483/5000000000) (34462483/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-188532921/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1850834987/10000000000) := imul_px (-188532921/1000000000) (-1850834987/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-79337289/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-755985479/10000000000) := imul_px (-79337289/1000000000) (-755985479/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13166152203/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-25552685629/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (16023540839/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (16432593683/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (12476897279/10000000000) (518417243/400000000) hM hS23 (by norm_num)
  have e2 := imul_nn (36052966887/10000000000) (37127391353/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (-4336257183/1000000000) (-42569204701/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (322955771/625000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (7518617727/10000000000) := iadd (322955771/625000000) (7518617727/10000000000) (iadd (24264932083/5000000000) (12521955607/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14873637567/5000000000) (-7186692833/2500000000) hT hS23 (by norm_num)
  have f2 := imul_py (-16175834407/10000000000) (-156479891/100000000) hM hI23 (by norm_num)
  have f3 := icmul (-1824757647/1000000000) (-17387666017/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (3288379983/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (1135327909/2000000000) := isub (3288379983/10000000000) (1135327909/2000000000) (isub (-7049643017/5000000000) (-502837477/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (322955771/625000000)^2 ≤ PRe 23 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3288379983/10000000000)^2 ≤ PIm 23 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 23 σ t (65/128) (131/256) (723/640) (3413641/16777216) (322955771/625000000) (3288379983/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp295 rp296 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4957788997/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1247230703/2500000000) := imul_nn (4957788997/10000000000) (1247230703/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4916680939/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4947850523/10000000000) := imul_nn (4916680939/10000000000) (4947850523/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14957788997/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3747230703/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4916680939/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4947850523/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp297 rp298 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (918725627/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1875613667/10000000000) := imul_nn (918725627/5000000000) (1875613667/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1339788233/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5392672167/10000000000) := imul_nn (1339788233/2500000000) (5392672167/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16795240251/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16864536479/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10275833871/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1034052269/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp299 rp300 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (21531251/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (27586539/5000000000) := imul_nn (21531251/10000000000) (27586539/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4892551133/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4919410349/10000000000) := imul_nn (4892551133/10000000000) (4919410349/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8408385751/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16919709557/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3792096251/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15259933039/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp301 rp302 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-537547177/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-103588093/1000000000) := imul_px (-537547177/5000000000) (-103588093/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (4228190929/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2131506589/5000000000) := imul_nn (4228190929/10000000000) (2131506589/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3935419287/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15883828627/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19396575933/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19522946217/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp303 rp304 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-437874227/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-341715673/2000000000) := imul_px (-437874227/2500000000) (-341715673/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1784240363/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3608477219/10000000000) := imul_nn (1784240363/5000000000) (3608477219/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (174877253/125000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7087625131/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22965056659/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5782855859/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp305 rp306 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1084928503/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-425083877/2000000000) := imul_px (-1084928503/5000000000) (-425083877/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (46366369/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (602076773/2000000000) := imul_nn (46366369/156250000) (602076773/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (5910161617/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12049830877/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1037300171/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26141807301/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp307 rp308 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2422521551/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2378988009/10000000000) := imul_px (-2422521551/10000000000) (-2378988009/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1218569133/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (248057731/1000000000) := imul_nn (1218569133/5000000000) (248057731/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (9397801683/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2417710717/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28369642541/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28622384611/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp309 rp310 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-80239443/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2525129279/10000000000) := imul_px (-80239443/312500000) (-2525129279/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (986570181/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2016638547/10000000000) := imul_nn (986570181/5000000000) (2016638547/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6830139507/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7145713589/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30342782903/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15319511579/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp311 rp312 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-26395269/100000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2598432207/10000000000) := imul_px (-26395269/100000000) (-2598432207/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (784703657/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (80627251/500000000) := imul_nn (784703657/5000000000) (80627251/500000000) hp10 hs10 (by norm_num)
  have hS10 : (4190612607/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2273640691/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31912190217/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16125784089/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp313 rp314 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-665351401/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2622373021/10000000000) := imul_px (-665351401/2500000000) (-2622373021/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (48714641/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1259861097/10000000000) := imul_nn (48714641/400000000) (1259861097/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1529207003/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1924908361/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16565028121/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1340457171/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp315 rp316 h1 h2
  have hx12 : (2931159/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2943529/1048576) := imul_nn (2931159/1048576) (2943529/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5737/2048) (6185/1048576) (by norm_num) hx12
  have hc12 : (-1889231443/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1881323197/2000000000) := cos_encl2 _ (5737/2048) (isub (-1889231443/2000000000) (-1881323197/2000000000) (imul_py (-589154287/625000000) (-294572019/312500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19688623/10000000000) (19688623/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (656451427/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (678703759/2000000000) := sin_encl2 _ (5737/2048) (iadd (656451427/2000000000) (678703759/2000000000) (imul_nn (3337858931/10000000000) (3337916999/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-13900449/2500000000) (13900449/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2648610503/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2612042953/10000000000) := imul_px (-2648610503/10000000000) (-2612042953/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (182284397/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (951509627/10000000000) := imul_nn (182284397/2000000000) (951509627/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2238807/20000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-5368239/78125000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34041478227/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17231469451/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp317 rp318 h1 h2
  have hx13 : (3025737/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3038391/1048576) := imul_nn (3025737/1048576) (3038391/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2961/1024) (6327/1048576) (by norm_num) hx13
  have hc13 : (-9704073839/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1934808459/2000000000) := cos_encl2 _ (2961/1024) (isub (-9704073839/10000000000) (-1934808459/2000000000) (imul_py (-4844573129/5000000000) (-2422242469/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-14927581/10000000000) (14927581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2415444921/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (633104147/2500000000) := sin_encl2 _ (2961/1024) (iadd (2415444921/10000000000) (633104147/2500000000) (imul_nn (618477059/2500000000) (2473953273/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11692663/2000000000) (11692663/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-104469277/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-161105623/625000000) := imul_px (-104469277/400000000) (-161105623/625000000) hp13 hc13 (by norm_num)
  have hi13 : (128721127/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (681568727/10000000000) := imul_nn (128721127/2000000000) (681568727/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-149245417/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-40810307/125000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17342541931/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35144507629/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp319 rp320 h1 h2
  have hx14 : (3113101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3126131/1048576) := imul_nn (3113101/1048576) (3126131/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6093/2048) (6515/1048576) (by norm_num) hx14
  have hc14 : (-1974402777/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2462807423/2500000000) := cos_encl2 _ (6093/2048) (isub (-1974402777/2000000000) (-2462807423/2500000000) (imul_py (-2465429241/2500000000) (-9861526613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10296921/10000000000) (10296921/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (199495463/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (859270551/5000000000) := sin_encl2 _ (6093/2048) (iadd (199495463/1250000000) (859270551/5000000000) (imul_nn (207154551/1250000000) (828634199/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-478693/78125000) (478693/78125000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-31975753/125000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-101059691/400000000) := imul_px (-31975753/125000000) (-101059691/400000000) hp14 hc14 (by norm_num)
  have hi14 : (3197721/78125000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (445312549/10000000000) := imul_nn (3197721/78125000) (445312549/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1257839133/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1158263367/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (701887843/200000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (17794910089/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp321 rp322 h1 h2
  have hx15 : (3194191/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3207857/1048576) := imul_nn (3194191/1048576) (3207857/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1563/512) (6833/1048576) (by norm_num) hx15
  have hc15 : (-9966329797/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4977276361/5000000000) := cos_encl2 _ (1563/512) (isub (-9966329797/10000000000) (-4977276361/5000000000) (imul_py (-4980273501/5000000000) (-9960335517/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1156559/2000000000) (1156559/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (205621897/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (952321377/10000000000) := sin_encl2 _ (1563/512) (iadd (205621897/2500000000) (952321377/10000000000) (imul_nn (887395061/10000000000) (55463369/625000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64907473/10000000000) (64907473/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1246457737/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1231883031/5000000000) := imul_px (-1246457737/5000000000) (-1231883031/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (25445857/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (5955193/250000000) := imul_nn (25445857/1250000000) (5955193/250000000) hp15 hs15 (by norm_num)
  have hS15 : (-8782111139/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8255082897/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (17648979503/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17914013949/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp323 rp324 h1 h2
  have hx16 : (3270317/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3284307/1048576) := imul_nn (3270317/1048576) (3284307/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6401/2048) (6995/1048576) (by norm_num) hx16
  have hc16 : (-9999777543/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2499351631/2500000000) := cos_encl2 _ (6401/2048) (isub (-9999777543/10000000000) (-2499351631/2500000000) (imul_py (-4999351637/5000000000) (-9998480793/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1074269/10000000000) (1074269/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (94332309/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7116801/312500000) := sin_encl2 _ (6401/2048) (iadd (94332309/10000000000) (7116801/312500000) (imul_nn (80516589/5000000000) (161036763/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66700869/10000000000) (66700869/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-60500617/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-149586623/625000000) := imul_px (-60500617/250000000) (-149586623/625000000) hp16 hc16 (by norm_num)
  have hi16 : (22583219/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (6889287/1250000000) := imul_nn (22583219/10000000000) (6889287/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-11202135819/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2129693773/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (1412821689/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17941571097/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp325 rp326 h1 h2
  have hx17 : (3341863/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3356121/1048576) := imul_nn (3341863/1048576) (3356121/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6541/2048) (7129/1048576) (by norm_num) hx17
  have hc17 : (-156092207/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9982568311/10000000000) := cos_encl2 _ (6541/2048) (isub (-156092207/156250000) (-9982568311/10000000000) (imul_py (-499317509/500000000) (-9986119379/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-887767/2500000000) (887767/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-590206889/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-227202767/5000000000) := sin_encl2 _ (6541/2048) (iadd (-590206889/10000000000) (-227202767/5000000000) (imul_py (-65289031/1250000000) (-20892007/400000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-67894641/10000000000) (67894641/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2343784533/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-231628363/1000000000) := imul_px (-2343784533/10000000000) (-231628363/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (-138471617/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-26359251/2500000000) := imul_px (-138471617/10000000000) (-26359251/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-423310011/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2592950499/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2198879413/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3577770519/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp327 rp328 h1 h2
  have hx18 : (3409323/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3423829/1048576) := imul_nn (3409323/1048576) (3423829/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6673/2048) (7253/1048576) (by norm_num) hx18
  have hc18 : (-9940027721/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4961840673/5000000000) := cos_encl2 _ (6673/2048) (isub (-9940027721/10000000000) (-4961840673/5000000000) (imul_py (-9931973333/10000000000) (-4965867867/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2013597/2500000000) (2013597/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1233133111/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1095706337/10000000000) := sin_encl2 _ (6673/2048) (iadd (-1233133111/10000000000) (-1095706337/10000000000) (imul_py (-1164433653/10000000000) (-232881159/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34349729/5000000000) (34349729/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2264860399/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-558936747/2500000000) := imul_px (-2264860399/10000000000) (-558936747/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-280972491/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-246856187/10000000000) := imul_px (-280972491/10000000000) (-246856187/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-15810780751/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15200499483/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (34901098117/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (35530849003/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (7362741937/10000000000) (7720107789/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (39263735381/10000000000) (2508672249/625000000) hT hI18 (by norm_num)
  have e3 := icmul (-20383743591/5000000000) (-5030430723/1250000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (732373767/1250000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (7615417989/10000000000) := iadd (732373767/1250000000) (7615417989/10000000000) (iadd (23313238659/5000000000) (47858863773/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-893062069/500000000) (-8550280959/5000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-3469809473/2000000000) (-84526097/50000000) hM hI18 (by norm_num)
  have f3 := icmul (-2528752419/5000000000) (-2221705683/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (1743694693/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (1061198057/2000000000) := isub (1743694693/5000000000) (1061198057/2000000000) (isub (-47801099/500000000) (248485447/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (732373767/1250000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1743694693/5000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (131/256) (33/64) (723/640) (3822731/16777216) (732373767/1250000000) (1743694693/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨25, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp251 rp252 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt199.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt199.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt199.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt199.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (309693151/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (199388901/400000000) := imul_nn (309693151/625000000) (199388901/400000000) hp2 hc2 (by norm_num)
  have hi2 : (1236958939/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2488735921/5000000000) := imul_nn (1236958939/2500000000) (2488735921/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (934693151/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (599388901/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1236958939/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2488735921/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp253 rp254 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt200.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt200.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt200.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt200.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (454389489/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (370684197/2000000000) := imul_nn (454389489/2500000000) (370684197/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5392605861/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2712666729/5000000000) := imul_nn (5392605861/10000000000) (2712666729/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4193162093/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1683814351/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10340441617/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (104028053/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp255 rp256 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt201.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt201.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt201.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt201.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-2221329/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (11665929/5000000000) := imul_px (-2221329/2500000000) (11665929/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4919371707/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (494616009/1000000000) := imul_nn (4919371707/10000000000) (494616009/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (1047735191/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2107684421/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3814953331/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1534896539/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp257 rp258 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt202.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt202.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt202.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt202.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1113605447/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-536605483/5000000000) := imul_px (-1113605447/10000000000) (-536605483/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (212338261/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1070550777/2500000000) := imul_nn (212338261/500000000) (1070550777/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (15650157609/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7894132201/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1219161159/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9815584249/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp259 rp260 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt203.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt203.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt203.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt203.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1793476989/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1750770091/10000000000) := imul_px (-1793476989/10000000000) (-1750770091/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (447378699/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3619166561/10000000000) := imul_nn (447378699/1250000000) (3619166561/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (692834031/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14037494311/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2885701017/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23250335059/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp261 rp262 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt204.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt204.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt204.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt204.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-34577837/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2167840473/10000000000) := imul_px (-34577837/156250000) (-2167840473/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (23766223/80000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (30143959/100000000) := imul_nn (23766223/80000000) (30143959/100000000) hp7 hs7 (by norm_num)
  have hS7 : (2910924763/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5934826919/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26056386011/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26264730959/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp263 rp264 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt205.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt205.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt205.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt205.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2466364497/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-484497661/2000000000) := imul_px (-2466364497/10000000000) (-484497661/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (608307407/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2477088263/10000000000) := imul_nn (608307407/2500000000) (2477088263/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1835466911/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9447165533/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28489615639/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14370909611/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp265 rp266 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt206.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt206.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt206.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt206.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2610239469/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2567441389/10000000000) := imul_px (-2610239469/10000000000) (-2567441389/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1963718729/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (50189287/250000000) := imul_nn (1963718729/10000000000) (50189287/250000000) hp9 hs9 (by norm_num)
  have hS9 : (3283547543/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (429982759/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (951666699/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15374695351/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp267 rp268 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt207.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt207.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt207.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt207.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-670116893/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2638998063/10000000000) := imul_px (-670116893/2500000000) (-2638998063/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (155500559/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (319747707/2000000000) := imul_nn (155500559/1000000000) (319747707/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1943313757/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4240726081/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16004169979/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32348129237/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp269 rp270 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt208.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt208.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt208.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt208.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-16876433/62500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2661021229/10000000000) := imul_px (-16876433/62500000) (-2661021229/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1199336379/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (155206929/1250000000) := imul_nn (1199336379/10000000000) (155206929/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (593199117/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (394926213/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33207676337/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33589784669/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp271 rp272 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt209.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt209.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt209.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt209.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-268508673/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2648554623/10000000000) := imul_px (-268508673/1000000000) (-2648554623/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (88939931/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (185865137/2000000000) := imul_nn (88939931/1000000000) (185865137/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-93668031/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1068849771/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34097075647/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17259555177/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp273 rp274 h1 h2
  have hx13 : (379793/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (381423/131072) := imul_nn (379793/131072) (381423/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5947/2048) (815/131072) (by norm_num) hx13
  have hc13 : (-9733269617/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4851894497/5000000000) := cos_encl2 _ (5947/2048) (isub (-9733269617/10000000000) (-4851894497/5000000000) (imul_py (-2429655811/2500000000) (-9718435367/10000000000) pt210.1 hd13.1 (by norm_num)) (imul_px (-14646373/10000000000) (14646373/10000000000) pt210.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (286877583/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (483185231/2000000000) := sin_encl2 _ (5947/2048) (iadd (286877583/1250000000) (483185231/2000000000) (imul_nn (2355450641/10000000000) (1177748089/5000000000) pt210.2 hd13.1 (by norm_num)) (imul_nx (-60429977/10000000000) (60429977/10000000000) pt210.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1322984181/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-261165237/1000000000) := imul_px (-1322984181/5000000000) (-261165237/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (308837927/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (656764317/10000000000) := imul_nn (308837927/5000000000) (656764317/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2072328429/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3680502141/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34714751501/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35175874671/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp275 rp276 h1 h2
  have hx14 : (1562865/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1569551/524288) := imul_nn (1562865/524288) (1569551/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3059/1024) (3343/524288) (by norm_num) hx14
  have hc14 : (-989101087/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9871212343/10000000000) := cos_encl2 _ (3059/1024) (isub (-989101087/1000000000) (-9871212343/10000000000) (imul_py (-4940606021/5000000000) (-9881011171/10000000000) pt211.1 hd14.1 (by norm_num)) (imul_px (-2449707/2500000000) (2449707/2500000000) pt211.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1473729143/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (399942717/2500000000) := sin_encl2 _ (3059/1024) (iadd (1473729143/10000000000) (399942717/2500000000) (imul_nn (307346877/2000000000) (768382813/5000000000) pt211.2 hd14.1 (by norm_num)) (imul_nx (-31502621/5000000000) (31502621/5000000000) pt211.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1294770421/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-99916/390625) := imul_px (-1294770421/5000000000) (-99916/390625) hp14 hc14 (by norm_num)
  have hi14 : (381875839/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (209416007/5000000000) := imul_nn (381875839/10000000000) (209416007/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-67341977/100000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6238351741/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1754831367/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7118941337/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp277 rp278 h1 h2
  have hx15 : (200469/65536) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (201323/65536) := imul_nn (200469/65536) (201323/65536) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3139/1024) (427/65536) (by norm_num) hx15
  have hc15 : (-2493991909/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9965840781/10000000000) := cos_encl2 _ (3139/1024) (isub (-2493991909/2500000000) (-9965840781/10000000000) (imul_py (-9971010031/10000000000) (-4985399193/5000000000) pt212.1 hd15.1 (by norm_num)) (imul_px (-991521/2000000000) (991521/2000000000) pt212.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (347955617/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (412929839/5000000000) := sin_encl2 _ (3139/1024) (iadd (347955617/5000000000) (412929839/5000000000) (imul_nn (38043869/500000000) (190223383/2500000000) pt212.2 hd15.1 (by norm_num)) (imul_nx (-32483073/5000000000) (32483073/5000000000) pt212.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2521862657/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-311598773/1250000000) := imul_px (-2521862657/10000000000) (-311598773/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (174070681/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (104386099/5000000000) := imul_nn (174070681/10000000000) (104386099/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9256060357/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-349245677/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35270698021/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35803478883/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp279 rp280 h1 h2
  have hx16 : (1642153/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1648983/524288) := imul_nn (1642153/524288) (1648983/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1607/512) (3415/524288) (by norm_num) hx16
  have hc16 : (-5000073797/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9999554963/10000000000) := cos_encl2 _ (1607/512) (isub (-5000073797/5000000000) (-9999554963/10000000000) (imul_py (-4999978673/5000000000) (-9999745211/10000000000) pt213.1 hd16.1 (by norm_num)) (imul_px (-23781/1250000000) (23781/1250000000) pt213.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-17964277/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (94343423/10000000000) := sin_encl2 _ (1607/512) (iadd (-17964277/5000000000) (94343423/10000000000) (imul_nn (7301781/2500000000) (5841549/2000000000) pt213.2 hd16.1 (by norm_num)) (imul_nx (-32567839/5000000000) (32567839/5000000000) pt213.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1223233813/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2419967833/10000000000) := imul_px (-1223233813/5000000000) (-2419967833/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-351587/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (23080473/10000000000) := imul_px (-351587/400000000) (23080473/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11702527983/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5575554879/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17630954173/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8956639839/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp281 rp282 h1 h2
  have hx17 : (419515/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (421317/131072) := imul_nn (419515/131072) (421317/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6569/2048) (901/131072) (by norm_num) hx17
  have hc17 : (-9982804693/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2493377941/2500000000) := cos_encl2 _ (6569/2048) (isub (-9982804693/10000000000) (-2493377941/2500000000) (imul_py (-1995655221/2000000000) (-311813761/312500000) pt214.1 hd17.1 (by norm_num)) (imul_nx (-1132147/2500000000) (1132147/2500000000) pt214.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-29095313/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-590184233/10000000000) := sin_encl2 _ (6569/2048) (iadd (-29095313/400000000) (-590184233/10000000000) (imul_py (-41174457/625000000) (-329387873/5000000000) pt214.2 hd17.1 (by norm_num)) (imul_nx (-68591513/10000000000) (68591513/10000000000) pt214.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-236818449/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-467987267/2000000000) := imul_px (-236818449/1000000000) (-467987267/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-34510877/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-1107729/80000000) := imul_px (-34510877/2000000000) (-1107729/80000000) hp17 hs17 (by norm_num)
  have hS17 : (-14070712473/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13491046093/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (35089353961/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (35688093231/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp283 rp284 h1 h2
  have hx18 : (3423789/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3438035/1048576) := imul_nn (3423789/1048576) (3438035/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6701/2048) (7123/1048576) (by norm_num) hx18
  have hc18 : (-9923957281/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-619129073/625000000) := cos_encl2 _ (6701/2048) (isub (-9923957281/10000000000) (-619129073/625000000) (imul_py (-9915125609/10000000000) (-247872421/250000000) pt215.1 hd18.1 (by norm_num)) (imul_nx (-1103959/1250000000) (1103959/1250000000) pt215.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1367462963/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1232725629/10000000000) := sin_encl2 _ (6701/2048) (iadd (-1367462963/10000000000) (-1232725629/10000000000) (imul_py (-260021859/2000000000) (-1300079297/10000000000) pt215.2 hd18.1 (by norm_num)) (imul_nx (-16838417/2500000000) (16838417/2500000000) pt215.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2286873371/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-141069937/625000000) := imul_px (-2286873371/10000000000) (-141069937/625000000) hp18 hc18 (by norm_num)
  have hi18 : (-63023541/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-280879277/10000000000) := imul_px (-63023541/2000000000) (-280879277/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4089396461/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3149633017/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1086694883/312500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (17703606977/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp285 rp286 h1 h2
  have hx19 : (3487477/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3502347/1048576) := imul_nn (3487477/1048576) (3502347/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3413/1024) (7435/1048576) (by norm_num) hx19
  have hc19 : (-245771239/250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9803623381/10000000000) := cos_encl2 _ (3413/1024) (isub (-245771239/250000000) (-9803623381/10000000000) (imul_py (-4908679933/5000000000) (-392684523/400000000) pt216.1 hd19.1 (by norm_num)) (imul_nx (-6744847/5000000000) (6744847/5000000000) pt216.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1972094639/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-366565097/2000000000) := sin_encl2 _ (3413/1024) (iadd (-1972094639/10000000000) (-366565097/2000000000) (imul_py (-76099359/400000000) (-1902436149/10000000000) pt216.2 hd19.1 (by norm_num)) (imul_nx (-8701333/1250000000) (8701333/1250000000) pt216.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-551016067/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-108641091/500000000) := imul_px (-551016067/2500000000) (-108641091/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-44214117/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-203108741/5000000000) := imul_px (-44214117/1000000000) (-203108741/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-290025783/156250000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-3584197381/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (17166047543/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4375124559/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp287 rp288 h1 h2
  have hx20 : (3548321/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3563359/1048576) := imul_nn (3548321/1048576) (3563359/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6945/2048) (7519/1048576) (by norm_num) hx20
  have hc20 : (-4854008161/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-386894109/400000000) := cos_encl2 _ (6945/2048) (isub (-4854008161/5000000000) (-386894109/400000000) (imul_py (-969030909/1000000000) (-9690059957/10000000000) pt217.1 hd20.1 (by norm_num)) (imul_nx (-553351/312500000) (553351/312500000) pt217.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-253888069/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-599961261/2500000000) := sin_encl2 _ (6945/2048) (iadd (-253888069/1000000000) (-599961261/2500000000) (imul_py (-2469394611/10000000000) (-2469331123/10000000000) pt217.2 hd20.1 (by norm_num)) (imul_nx (-69486079/10000000000) (69486079/10000000000) pt217.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2120564657/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2088191809/10000000000) := imul_px (-2120564657/10000000000) (-2088191809/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-34661179/625000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-518109389/10000000000) := imul_px (-34661179/625000000) (-518109389/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20682214769/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10004589357/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (16888758111/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (34482887083/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp289 rp290 h1 h2
  have hx21 : (1802999/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1810697/524288) := imul_nn (1802999/524288) (1810697/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3529/1024) (3849/524288) (by norm_num) hx21
  have hc21 : (-597587823/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-37176169/39062500) := cos_encl2 _ (3529/1024) (isub (-597587823/625000000) (-37176169/39062500) (imul_py (-38157523/40000000) (-4769561841/5000000000) pt218.1 hd21.1 (by norm_num)) (imul_nx (-11012209/5000000000) (11012209/5000000000) pt218.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1535034043/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-732480677/2500000000) := sin_encl2 _ (3529/1024) (iadd (-1535034043/5000000000) (-732480677/2500000000) (imul_py (-150001791/500000000) (-1499977487/5000000000) pt218.2 hd21.1 (by norm_num)) (imul_nx (-35016133/5000000000) (35016133/5000000000) pt218.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-63669657/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1002005137/5000000000) := imul_px (-63669657/312500000) (-1002005137/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-32709867/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-616952187/10000000000) := imul_px (-32709867/500000000) (-616952187/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22719643793/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5503297247/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (16561659441/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (2116620931/625000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp291 rp292 h1 h2
  have hx22 : (3661255/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3676729/1048576) := imul_nn (3661255/1048576) (3676729/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3583/1024) (7737/1048576) (by norm_num) hx22
  have hc22 : (-187876067/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4670958843/5000000000) := cos_encl2 _ (3583/1024) (isub (-187876067/200000000) (-4670958843/5000000000) (imul_py (-374719521/400000000) (-9367733011/10000000000) pt219.1 hd22.1 (by norm_num)) (imul_nx (-1032613/400000000) (1032613/400000000) pt219.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1783903977/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1714733923/5000000000) := sin_encl2 _ (3583/1024) (iadd (-1783903977/5000000000) (-1714733923/5000000000) (imul_py (-3498685521/10000000000) (-3498590279/10000000000) pt219.2 hd22.1 (by norm_num)) (imul_nx (-69122433/10000000000) (69122433/10000000000) pt219.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-977491127/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-384169433/2000000000) := imul_px (-977491127/5000000000) (-384169433/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-148502177/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-705153247/10000000000) := imul_px (-148502177/2000000000) (-705153247/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-24674626047/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23934036153/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (32380807997/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (33160781649/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp293 rp294 h1 h2
  have hx23 : (3713853/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3729603/1048576) := imul_nn (3713853/1048576) (3729603/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7269/2048) (7875/1048576) (by norm_num) hx23
  have hc23 : (-2302509309/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4575109729/5000000000) := cos_encl2 _ (7269/2048) (isub (-2302509309/2500000000) (-4575109729/5000000000) (imul_py (-2295064449/2500000000) (-4589999449/5000000000) pt220.1 hd23.1 (by norm_num)) (imul_nx (-372243/125000000) (372243/125000000) pt220.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-403415247/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-389614977/1000000000) := sin_encl2 _ (7269/2048) (iadd (-403415247/1000000000) (-389614977/1000000000) (imul_py (-3965207033/10000000000) (-3965095207/10000000000) pt220.2 hd23.1 (by norm_num)) (imul_nx (-68945437/10000000000) (68945437/10000000000) pt220.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-187395577/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-229889691/1250000000) := imul_px (-187395577/1000000000) (-229889691/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-820824401/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-156618699/2000000000) := imul_px (-820824401/10000000000) (-156618699/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-26548581817/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-25773153681/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (7889995899/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (16188844077/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp329 rp330 h1 h2
  have hx24 : (3764605/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3780227/1048576) := imul_nn (3764605/1048576) (3780227/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (921/256) (7811/1048576) (by norm_num) hx24
  have hc24 : (-1802147691/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4472437323/5000000000) := cos_encl2 _ (921/256) (isub (-1802147691/2000000000) (-4472437323/5000000000) (imul_py (-8977931097/10000000000) (-2244420501/2500000000) pt221.1 hd24.1 (by norm_num)) (imul_nx (-16403679/5000000000) (16403679/5000000000) pt221.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-13972039/31250000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4337174371/10000000000) := sin_encl2 _ (921/256) (iadd (-13972039/31250000) (-4337174371/10000000000) (imul_py (-4404174523/10000000000) (-550506541/1250000000) pt221.2 hd24.1 (by norm_num)) (imul_nx (-66877957/10000000000) (66877957/10000000000) pt221.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-358841151/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1759113817/10000000000) := imul_px (-358841151/2000000000) (-1759113817/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-445134887/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-852955873/10000000000) := imul_px (-445134887/5000000000) (-852955873/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-7085696893/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13766133749/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (15334856911/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (31524732281/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp331 rp332 h1 h2
  have hx25 : (3812961/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3829151/1048576) := imul_nn (3812961/1048576) (3829151/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7463/2048) (8095/1048576) (by norm_num) hx25
  have hc25 : (-4400614683/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8726613169/10000000000) := cos_encl2 _ (7463/2048) (isub (-4400614683/5000000000) (-8726613169/10000000000) (imul_py (-8764051849/10000000000) (-4381895343/5000000000) pt222.1 hd25.1 (by norm_num)) (imul_nx (-37177517/10000000000) (37177517/10000000000) pt222.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-610425367/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4747942579/10000000000) := sin_encl2 _ (7463/2048) (iadd (-610425367/1250000000) (-4747942579/10000000000) (imul_py (-4815744511/10000000000) (-1203900251/2500000000) pt222.2 hd25.1 (by norm_num)) (imul_nx (-2706337/400000000) (2706337/400000000) pt222.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1716533437/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-168071199/1000000000) := imul_px (-1716533437/10000000000) (-168071199/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-952426539/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-914435401/10000000000) := imul_px (-952426539/10000000000) (-914435401/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30059321009/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-912905609/312500000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (29717287283/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (382628711/125000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_nx (713207507/500000000) (739741103/500000000) hM hS25 (by norm_num)
  have e2 := imul_nn (33571247977/10000000000) (8680888881/2500000000) hT hI25 (by norm_num)
  have e3 := icmul (-1716533437/400000000) (-168071199/40000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (307628887/625000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (3750288917/5000000000) := iadd (307628887/625000000) (3750288917/5000000000) (iadd (47835398117/10000000000) (3094898599/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3409854227/1000000000) (-6600307553/2000000000) hT hS25 (by norm_num)
  have f2 := imul_py (-1883250687/1250000000) (-14510394181/10000000000) hM hI25 (by norm_num)
  have f3 := icmul (-952426539/400000000) (-914435401/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (409092117/1250000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (2937565603/5000000000) := isub (409092117/1250000000) (2937565603/5000000000) (isub (-19588148089/10000000000) (-17935532269/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (307628887/625000000)^2 ≤ PRe 25 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (409092117/1250000000)^2 ≤ PIm 25 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 25 σ t (65/128) (131/256) (363/320) (3272117/16777216) (307628887/625000000) (409092117/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨20, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp295 rp296 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt199.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt199.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt199.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt199.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4941692189/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4971244293/10000000000) := imul_nn (4941692189/10000000000) (4971244293/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (986891429/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (992802643/2000000000) := imul_nn (986891429/2000000000) (992802643/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14941692189/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14971244293/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (986891429/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (992802643/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp297 rp298 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt200.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt200.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt200.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt200.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (904887329/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1845484137/10000000000) := imul_nn (904887329/5000000000) (1845484137/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1073902639/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5402100717/10000000000) := imul_nn (1073902639/2000000000) (5402100717/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16751466847/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1681672843/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (515198517/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2591528483/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp299 rp300 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt201.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt201.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt201.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt201.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-883733/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (464117/200000000) := imul_px (-883733/1000000000) (464117/200000000) hp4 hc4 (by norm_num)
  have hi4 : (611600553/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2459723787/5000000000) := imul_nn (611600553/1250000000) (2459723787/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16742629517/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (420998357/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3799193691/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7642780753/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp301 rp302 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt202.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt202.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt202.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt202.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-553313149/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-106648497/1000000000) := imul_px (-553313149/5000000000) (-106648497/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (4220150017/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2127682919/5000000000) := imul_nn (4220150017/10000000000) (2127682919/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15636003219/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1577344931/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19416924781/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1221307959/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp303 rp304 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt203.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt203.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt203.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt203.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-71238727/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1738559249/10000000000) := imul_px (-71238727/400000000) (-1738559249/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (888516863/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3593924261/10000000000) := imul_nn (888516863/2500000000) (3593924261/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3463758761/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14034890061/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22970992233/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4626970321/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp305 rp306 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt204.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt204.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt204.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt204.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1098111921/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1075712433/5000000000) := imul_px (-1098111921/5000000000) (-1075712433/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (36853527/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2991569491/10000000000) := imul_nn (36853527/125000000) (2991569491/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5829405601/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2376693039/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25919274393/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3265802637/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp307 rp308 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt205.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt205.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt205.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt205.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-305801489/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1201445339/5000000000) := imul_px (-305801489/1250000000) (-1201445339/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (150846569/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (614262231/2500000000) := imul_nn (150846569/625000000) (614262231/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (921239929/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9480574517/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28332819497/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1429173501/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp309 rp310 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt206.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt206.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt206.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt206.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-64698301/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1272749731/5000000000) := imul_px (-64698301/250000000) (-1272749731/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1946936351/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (995207263/5000000000) := imul_nn (1946936351/10000000000) (995207263/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (26497869/40000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1387015011/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3784969481/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15286942273/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp311 rp312 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt207.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt207.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt207.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt207.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-332058323/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-104614719/400000000) := imul_px (-332058323/1250000000) (-104614719/400000000) hp10 hc10 (by norm_num)
  have hi10 : (96317611/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (792211691/5000000000) := imul_nn (96317611/625000000) (792211691/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1984000333/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (107992677/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3977604703/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4019788491/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp313 rp314 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt208.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt208.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt208.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt208.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2675055231/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2636212413/10000000000) := imul_px (-2675055231/10000000000) (-2636212413/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (594077457/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (615039783/5000000000) := imul_nn (594077457/5000000000) (615039783/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (258589087/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1683494667/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16504496269/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16694193747/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp315 rp316 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt209.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt209.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt209.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt209.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2659149641/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2622970269/10000000000) := imul_px (-2659149641/10000000000) (-2622970269/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (880807943/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (920348693/10000000000) := imul_nn (880807943/10000000000) (920348693/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-683102103/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-469737801/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33889800481/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34308736187/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp317 rp318 h1 h2
  have hx13 : (379793/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (381423/131072) := imul_nn (379793/131072) (381423/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5947/2048) (815/131072) (by norm_num) hx13
  have hc13 : (-9733269617/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4851894497/5000000000) := cos_encl2 _ (5947/2048) (isub (-9733269617/10000000000) (-4851894497/5000000000) (imul_py (-2429655811/2500000000) (-9718435367/10000000000) pt210.1 hd13.1 (by norm_num)) (imul_px (-14646373/10000000000) (14646373/10000000000) pt210.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (286877583/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (483185231/2000000000) := sin_encl2 _ (5947/2048) (iadd (286877583/1250000000) (483185231/2000000000) (imul_nn (2355450641/10000000000) (1177748089/5000000000) pt210.2 hd13.1 (by norm_num)) (imul_nx (-60429977/10000000000) (60429977/10000000000) pt210.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2619589609/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-323202013/1250000000) := imul_px (-2619589609/10000000000) (-323202013/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (611518077/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (325108381/5000000000) := imul_nn (611518077/10000000000) (325108381/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-797158763/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1762545853/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17250659279/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34958952949/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp319 rp320 h1 h2
  have hx14 : (1562865/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1569551/524288) := imul_nn (1562865/524288) (1569551/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3059/1024) (3343/524288) (by norm_num) hx14
  have hc14 : (-989101087/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9871212343/10000000000) := cos_encl2 _ (3059/1024) (isub (-989101087/1000000000) (-9871212343/10000000000) (imul_py (-4940606021/5000000000) (-9881011171/10000000000) pt211.1 hd14.1 (by norm_num)) (imul_px (-2449707/2500000000) (2449707/2500000000) pt211.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1473729143/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (399942717/2500000000) := sin_encl2 _ (3059/1024) (iadd (1473729143/10000000000) (399942717/2500000000) (imul_nn (307346877/2000000000) (768382813/5000000000) pt211.2 hd14.1 (by norm_num)) (imul_nx (-31502621/5000000000) (31502621/5000000000) pt211.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-512596557/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1265808559/5000000000) := imul_px (-512596557/2000000000) (-1265808559/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (377959443/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (414536517/10000000000) := imul_nn (377959443/10000000000) (414536517/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-32743883/50000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-757088603/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34879278001/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (17686744733/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp321 rp322 h1 h2
  have hx15 : (200469/65536) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (201323/65536) := imul_nn (200469/65536) (201323/65536) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3139/1024) (427/65536) (by norm_num) hx15
  have hc15 : (-2493991909/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9965840781/10000000000) := cos_encl2 _ (3139/1024) (isub (-2493991909/2500000000) (-9965840781/10000000000) (imul_py (-9971010031/10000000000) (-4985399193/5000000000) pt212.1 hd15.1 (by norm_num)) (imul_px (-991521/2000000000) (991521/2000000000) pt212.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (347955617/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (412929839/5000000000) := sin_encl2 _ (3139/1024) (iadd (347955617/5000000000) (412929839/5000000000) (imul_nn (38043869/500000000) (190223383/2500000000) pt212.2 hd15.1 (by norm_num)) (imul_nx (-32483073/5000000000) (32483073/5000000000) pt212.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2495326223/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2466559873/10000000000) := imul_px (-2495326223/10000000000) (-2466559873/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (172239027/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (206575381/10000000000) := imul_nn (172239027/10000000000) (206575381/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9044102823/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8523268697/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8762879257/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35580064847/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp323 rp324 h1 h2
  have hx16 : (1642153/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1648983/524288) := imul_nn (1642153/524288) (1648983/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1607/512) (3415/524288) (by norm_num) hx16
  have hc16 : (-5000073797/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9999554963/10000000000) := cos_encl2 _ (1607/512) (isub (-5000073797/5000000000) (-9999554963/10000000000) (imul_py (-4999978673/5000000000) (-9999745211/10000000000) pt213.1 hd16.1 (by norm_num)) (imul_px (-23781/1250000000) (23781/1250000000) pt213.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-17964277/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (94343423/10000000000) := sin_encl2 _ (1607/512) (iadd (-17964277/5000000000) (94343423/10000000000) (imul_nn (7301781/2500000000) (5841549/2000000000) pt213.2 hd16.1 (by norm_num)) (imul_nx (-32567839/5000000000) (32567839/5000000000) pt213.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-484022847/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1196950153/5000000000) := imul_px (-484022847/2000000000) (-1196950153/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-8694993/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (456637/200000000) := imul_px (-8694993/10000000000) (456637/200000000) hp16 hs16 (by norm_num)
  have hS16 : (-5732108529/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-10917169003/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7008564407/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (35602896697/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp325 rp326 h1 h2
  have hx17 : (419515/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (421317/131072) := imul_nn (419515/131072) (421317/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6569/2048) (901/131072) (by norm_num) hx17
  have hc17 : (-9982804693/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2493377941/2500000000) := cos_encl2 _ (6569/2048) (isub (-9982804693/10000000000) (-2493377941/2500000000) (imul_py (-1995655221/2000000000) (-311813761/312500000) pt214.1 hd17.1 (by norm_num)) (imul_nx (-1132147/2500000000) (1132147/2500000000) pt214.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-29095313/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-590184233/10000000000) := sin_encl2 _ (6569/2048) (iadd (-29095313/400000000) (-590184233/10000000000) (imul_py (-41174457/625000000) (-329387873/5000000000) pt214.2 hd17.1 (by norm_num)) (imul_nx (-68591513/10000000000) (68591513/10000000000) pt214.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-585529893/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1157091107/5000000000) := imul_px (-585529893/2500000000) (-1157091107/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-85327601/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-136942121/10000000000) := imul_px (-85327601/5000000000) (-136942121/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-1380633663/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13231351217/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (34872166833/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2216622161/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp327 rp328 h1 h2
  have hx18 : (3423789/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3438035/1048576) := imul_nn (3423789/1048576) (3438035/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6701/2048) (7123/1048576) (by norm_num) hx18
  have hc18 : (-9923957281/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-619129073/625000000) := cos_encl2 _ (6701/2048) (isub (-9923957281/10000000000) (-619129073/625000000) (imul_py (-9915125609/10000000000) (-247872421/250000000) pt215.1 hd18.1 (by norm_num)) (imul_nx (-1103959/1250000000) (1103959/1250000000) pt215.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1367462963/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1232725629/10000000000) := sin_encl2 _ (6701/2048) (iadd (-1367462963/10000000000) (-1232725629/10000000000) (imul_py (-260021859/2000000000) (-1300079297/10000000000) pt215.2 hd18.1 (by norm_num)) (imul_nx (-16838417/2500000000) (16838417/2500000000) pt215.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-565299677/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1115889083/5000000000) := imul_px (-565299677/2500000000) (-1115889083/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-311579887/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-277725827/10000000000) := imul_px (-311579887/10000000000) (-277725827/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8033767669/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15463129383/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (17280293473/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (35188228749/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp333 rp334 h1 h2
  have hx19 : (3487477/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3502347/1048576) := imul_nn (3487477/1048576) (3502347/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3413/1024) (7435/1048576) (by norm_num) hx19
  have hc19 : (-245771239/250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9803623381/10000000000) := cos_encl2 _ (3413/1024) (isub (-245771239/250000000) (-9803623381/10000000000) (imul_py (-4908679933/5000000000) (-392684523/400000000) pt216.1 hd19.1 (by norm_num)) (imul_nx (-6744847/5000000000) (6744847/5000000000) pt216.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1972094639/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-366565097/2000000000) := sin_encl2 _ (3413/1024) (iadd (-1972094639/10000000000) (-366565097/2000000000) (imul_py (-76099359/400000000) (-1902436149/10000000000) pt216.2 hd19.1 (by norm_num)) (imul_nx (-8701333/1250000000) (8701333/1250000000) pt216.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1089429507/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2147973867/10000000000) := imul_px (-1089429507/5000000000) (-2147973867/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-437084929/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-20078603/500000000) := imul_px (-437084929/10000000000) (-20078603/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-1140399647/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-70444413/40000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (34123502017/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (34786656689/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp335 rp336 h1 h2
  have hx20 : (3548321/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3563359/1048576) := imul_nn (3548321/1048576) (3563359/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6945/2048) (7519/1048576) (by norm_num) hx20
  have hc20 : (-4854008161/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-386894109/400000000) := cos_encl2 _ (6945/2048) (isub (-4854008161/5000000000) (-386894109/400000000) (imul_py (-969030909/1000000000) (-9690059957/10000000000) pt217.1 hd20.1 (by norm_num)) (imul_nx (-553351/312500000) (553351/312500000) pt217.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-253888069/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-599961261/2500000000) := sin_encl2 _ (6945/2048) (iadd (-253888069/1000000000) (-599961261/2500000000) (imul_py (-2469394611/10000000000) (-2469331123/10000000000) pt217.2 hd20.1 (by norm_num)) (imul_nx (-69486079/10000000000) (69486079/10000000000) pt217.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1047947109/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-64496811/312500000) := imul_px (-1047947109/5000000000) (-64496811/312500000) hp20 hc20 (by norm_num)
  have hi20 : (-548126949/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-256040873/5000000000) := imul_px (-548126949/10000000000) (-256040873/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2034228857/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9837500601/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (8393843767/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (34274574943/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (9530078707/10000000000) (9932758091/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (18964840761/5000000000) (38880220951/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (-1047947109/250000000) (-64496811/15625000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (5541875869/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (3767510001/5000000000) := iadd (5541875869/10000000000) (3767510001/5000000000) (iadd (47459760229/10000000000) (24406489521/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-23075783597/10000000000) (-555665073/250000000) hT hS20 (by norm_num)
  have f2 := imul_py (-16735632297/10000000000) (-8131536149/5000000000) hM hI20 (by norm_num)
  have f3 := icmul (-548126949/500000000) (-256040873/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (3428923621/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (5471568357/10000000000) := isub (3428923621/10000000000) (5471568357/10000000000) (isub (-6812711299/10000000000) (-5490970623/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5541875869/10000000000)^2 ≤ PRe 20 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3428923621/10000000000)^2 ≤ PIm 20 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 20 σ t (131/256) (33/64) (363/320) (1811043/8388608) (5541875869/10000000000) (3428923621/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (9/8) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (723/640) with g2 | g2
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
    rcases le_total t (723/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (9/8) ≤ |s.im| → |s.im| ≤ (363/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c61
end EM

#print axioms EM.RB_T120_c61.zeta_ne_zero_rect
