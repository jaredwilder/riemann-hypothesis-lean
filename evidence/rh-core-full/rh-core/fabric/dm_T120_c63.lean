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

namespace RB_T120_c63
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

theorem pt0 : ((1420067767/2000000000) ≤ Real.cos (25/32) ∧ Real.cos (25/32) ≤ (1775084709/2500000000)) ∧ ((3520837557/5000000000) ≤ Real.sin (25/32) ∧ Real.sin (25/32) ≤ (1408335023/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3264213701/10000000000) ≤ Real.cos (317/256) ∧ Real.cos (317/256) ≤ (1632106851/5000000000)) ∧ ((9452243591/10000000000) ≤ Real.sin (317/256) ∧ Real.sin (317/256) ≤ (1181530449/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((39039831/5000000000) ≤ Real.cos (3201/2048) ∧ Real.cos (3201/2048) ≤ (78079663/10000000000)) ∧ ((9999695173/10000000000) ≤ Real.sin (3201/2048) ∧ Real.sin (3201/2048) ≤ (4999847587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1206265081/5000000000) ≤ Real.cos (929/512) ∧ Real.cos (929/512) ≤ (-2412530161/10000000000)) ∧ ((4852311259/5000000000) ≤ Real.sin (929/512) ∧ Real.sin (929/512) ≤ (9704622519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5835158631/10000000000) ≤ Real.cos (4493/2048) ∧ Real.cos (4493/2048) ≤ (-583515863/1000000000)) ∧ ((126890897/156250000) ≤ Real.sin (4493/2048) ∧ Real.sin (4493/2048) ≤ (8121017409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6986021261/10000000000) ≤ Real.cos (4801/2048) ∧ Real.cos (4801/2048) ≤ (-349301063/500000000)) ∧ ((7155103559/10000000000) ≤ Real.sin (4801/2048) ∧ Real.sin (4801/2048) ≤ (178877589/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-983999243/1250000000) ≤ Real.cos (5073/2048) ∧ Real.cos (5073/2048) ≤ (-7871993943/10000000000)) ∧ ((1541746399/2500000000) ≤ Real.sin (5073/2048) ∧ Real.sin (5073/2048) ≤ (6166985597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8546658049/10000000000) ≤ Real.cos (1329/512) ∧ Real.cos (1329/512) ≤ (-33385383/39062500)) ∧ ((2595892727/5000000000) ≤ Real.sin (1329/512) ∧ Real.sin (1329/512) ≤ (1038357091/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2263508219/2500000000) ≤ Real.cos (173/64) ∧ Real.cos (173/64) ≤ (-72432263/80000000)) ∧ ((169821029/400000000) ≤ Real.sin (173/64) ∧ Real.sin (173/64) ≤ (2122762863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-589154287/625000000) ≤ Real.cos (5737/2048) ∧ Real.cos (5737/2048) ≤ (-9426468591/10000000000)) ∧ ((1668958499/5000000000) ≤ Real.sin (5737/2048) ∧ Real.sin (5737/2048) ≤ (3337916999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4844573129/5000000000) ≤ Real.cos (2961/1024) ∧ Real.cos (2961/1024) ≤ (-9689146257/10000000000)) ∧ ((309244159/1250000000) ≤ Real.sin (2961/1024) ∧ Real.sin (2961/1024) ≤ (2473953273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-2465429241/2500000000) ≤ Real.cos (6093/2048) ∧ Real.cos (6093/2048) ≤ (-9861716963/10000000000)) ∧ ((1657268397/10000000000) ≤ Real.sin (6093/2048) ∧ Real.sin (6093/2048) ≤ (828634199/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4980273501/5000000000) ≤ Real.cos (1563/512) ∧ Real.cos (1563/512) ≤ (-9960547001/10000000000)) ∧ ((887413903/10000000000) ≤ Real.sin (1563/512) ∧ Real.sin (1563/512) ≤ (55463369/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4999351637/5000000000) ≤ Real.cos (6401/2048) ∧ Real.cos (6401/2048) ≤ (-9998703273/10000000000)) ∧ ((80518381/5000000000) ≤ Real.sin (6401/2048) ∧ Real.sin (6401/2048) ≤ (161036763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((3538114591/5000000000) ≤ Real.cos (1607/2048) ∧ Real.cos (1607/2048) ≤ (7076229183/10000000000)) ∧ ((7065902671/10000000000) ≤ Real.sin (1607/2048) ∧ Real.sin (1607/2048) ≤ (441618917/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((128535919/400000000) ≤ Real.cos (2547/2048) ∧ Real.cos (2547/2048) ≤ (401674747/1250000000)) ∧ ((9469639563/10000000000) ≤ Real.sin (2547/2048) ∧ Real.sin (2547/2048) ≤ (2367409891/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((14603887/10000000000) ≤ Real.cos (1607/1024) ∧ Real.cos (1607/1024) ≤ (912743/625000000)) ∧ ((1249998667/1250000000) ≤ Real.sin (1607/1024) ∧ Real.sin (1607/1024) ≤ (9999989337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-620885899/2500000000) ≤ Real.cos (3731/2048) ∧ Real.cos (3731/2048) ≤ (-496708719/2000000000)) ∧ ((15135457/15625000) ≤ Real.sin (3731/2048) ∧ Real.sin (3731/2048) ≤ (9686692481/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-552160137/1250000000) ≤ Real.cos (2077/1024) ∧ Real.cos (2077/1024) ≤ (-883456219/2000000000)) ∧ ((1794297943/2000000000) ≤ Real.sin (2077/1024) ∧ Real.sin (2077/1024) ≤ (2242872429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-5906308467/10000000000) ≤ Real.cos (4511/2048) ∧ Real.cos (4511/2048) ≤ (-2953154233/5000000000)) ∧ ((504338677/625000000) ≤ Real.sin (4511/2048) ∧ Real.sin (4511/2048) ≤ (8069418833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-7055561091/10000000000) ≤ Real.cos (4821/2048) ∧ Real.cos (4821/2048) ≤ (-705556109/1000000000)) ∧ ((7086540601/10000000000) ≤ Real.sin (4821/2048) ∧ Real.sin (4821/2048) ≤ (3543270301/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-7934814691/10000000000) ≤ Real.cos (2547/1024) ∧ Real.cos (2547/1024) ≤ (-793481469/1000000000)) ∧ ((6085944119/10000000000) ≤ Real.sin (2547/1024) ∧ Real.sin (2547/1024) ≤ (152148603/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-1720386999/2000000000) ≤ Real.cos (2669/1024) ∧ Real.cos (2669/1024) ≤ (-4300967497/5000000000)) ∧ ((1274919467/2500000000) ≤ Real.sin (2669/1024) ∧ Real.sin (2669/1024) ≤ (5099677869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-9101140161/10000000000) ≤ Real.cos (5559/2048) ∧ Real.cos (5559/2048) ≤ (-28441063/31250000)) ∧ ((2071789551/5000000000) ≤ Real.sin (5559/2048) ∧ Real.sin (5559/2048) ≤ (4143579103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-1892987331/2000000000) ≤ Real.cos (5761/2048) ∧ Real.cos (5761/2048) ≤ (-4732468327/5000000000)) ∧ ((3227223903/10000000000) ≤ Real.sin (5761/2048) ∧ Real.sin (5761/2048) ≤ (100850747/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-2429655811/2500000000) ≤ Real.cos (5947/2048) ∧ Real.cos (5947/2048) ≤ (-9718623243/10000000000)) ∧ ((2355496177/10000000000) ≤ Real.sin (5947/2048) ∧ Real.sin (5947/2048) ≤ (1177748089/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-4940606021/5000000000) ≤ Real.cos (3059/1024) ∧ Real.cos (3059/1024) ≤ (-9881212041/10000000000)) ∧ ((98353/640000) ≤ Real.sin (3059/1024) ∧ Real.sin (3059/1024) ≤ (768382813/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-9971010031/10000000000) ≤ Real.cos (3139/1024) ∧ Real.cos (3139/1024) ≤ (-997101003/1000000000)) ∧ ((760893531/10000000000) ≤ Real.sin (3139/1024) ∧ Real.sin (3139/1024) ≤ (190223383/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-4999978673/5000000000) ≤ Real.cos (1607/512) ∧ Real.cos (1607/512) ≤ (-1999991469/2000000000)) ∧ ((456371/156250000) ≤ Real.sin (1607/512) ∧ Real.sin (1607/512) ≤ (5841549/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1236095759/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (497543311/1000000000) := imul_nn (1236095759/2500000000) (497543311/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (980677227/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2467235939/5000000000) := imul_nn (980677227/2000000000) (2467235939/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3736095759/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1497543311/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (980677227/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2467235939/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (914791349/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1867581763/10000000000) := imul_nn (914791349/5000000000) (1867581763/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5336203321/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5369579229/10000000000) := imul_nn (5336203321/10000000000) (5369579229/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8386982867/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16843014873/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (639974341/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10304051107/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (21414969/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (27437557/5000000000) := imul_nn (21414969/10000000000) (27437557/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1216532067/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4892842873/10000000000) := imul_nn (1216532067/2500000000) (4892842873/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16795380703/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16897889987/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3776429431/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (759844699/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-534178279/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-51469443/500000000) := imul_px (-534178279/5000000000) (-51469443/500000000) hp5 hc5 (by norm_num)
  have hi5 : (4201692023/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (847259233/2000000000) := imul_nn (4201692023/10000000000) (847259233/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (3145404829/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15868501127/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19307409747/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3886638029/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-347856201/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-848330863/5000000000) := imul_px (-347856201/2000000000) (-848330863/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3543592023/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1791654857/5000000000) := imul_nn (3543592023/10000000000) (1791654857/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (699387157/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14171839401/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2285100177/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23016499859/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2153426143/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-32958201/156250000) := imul_px (-2153426143/10000000000) (-32958201/156250000) hp7 hc7 (by norm_num)
  have hi7 : (1472488461/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1493794129/5000000000) := imul_nn (1472488461/5000000000) (1493794129/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11834316997/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12062514537/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6448994673/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26004088117/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2402923671/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2359741939/10000000000) := imul_px (-2402923671/10000000000) (-2359741939/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2417421759/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2460509767/10000000000) := imul_nn (2417421759/10000000000) (2460509767/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4715696663/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4851386299/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28213400451/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7116149471/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2545718383/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1251774463/5000000000) := imul_px (-2545718383/10000000000) (-1251774463/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (978138719/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (24992549/125000000) := imul_nn (978138719/5000000000) (24992549/125000000) hp9 hs9 (by norm_num)
  have hS9 : (6885674943/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (899902959/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30169677889/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7616000451/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-26158921/100000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-160947833/625000000) := imul_px (-26158921/100000000) (-160947833/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1555354529/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (799053/5000000) := imul_nn (1555354529/10000000000) (799053/5000000) hp10 hs10 (by norm_num)
  have hS10 : (4269782843/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (578007293/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15862516209/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8015526951/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2636593229/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-519584851/2000000000) := imul_px (-2636593229/10000000000) (-519584851/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (603255841/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1248115369/10000000000) := imul_nn (603255841/5000000000) (1248115369/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (816594807/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2026134089/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (329315441/100000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33310223173/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2931159/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2943529/1048576) := imul_nn (2931159/1048576) (2943529/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5737/2048) (6185/1048576) (by norm_num) hx12
  have hc12 : (-1889231443/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1881323197/2000000000) := cos_encl2 _ (5737/2048) (isub (-1889231443/2000000000) (-1881323197/2000000000) (imul_py (-589154287/625000000) (-294572019/312500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19688623/10000000000) (19688623/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (656451427/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (678703759/2000000000) := sin_encl2 _ (5737/2048) (iadd (656451427/2000000000) (678703759/2000000000) (imul_nn (3337858931/10000000000) (3337916999/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-13900449/2500000000) (13900449/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-655756409/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1293405661/5000000000) := imul_px (-655756409/2500000000) (-1293405661/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (451308947/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (942318299/10000000000) := imul_nn (451308947/5000000000) (942318299/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-494918011/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-560677233/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16917080997/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1070391921/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3025737/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3038391/1048576) := imul_nn (3025737/1048576) (3038391/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2961/1024) (6327/1048576) (by norm_num) hx13
  have hc13 : (-9704073839/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1934808459/2000000000) := cos_encl2 _ (2961/1024) (isub (-9704073839/10000000000) (-1934808459/2000000000) (imul_py (-4844573129/5000000000) (-2422242469/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-14927581/10000000000) (14927581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2415444921/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (633104147/2500000000) := sin_encl2 _ (2961/1024) (iadd (2415444921/10000000000) (633104147/2500000000) (imul_nn (618477059/2500000000) (2473953273/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11692663/2000000000) (11692663/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-517138979/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2551992417/10000000000) := imul_px (-517138979/2000000000) (-2551992417/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (637189391/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (84346749/1250000000) := imul_nn (637189391/10000000000) (84346749/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-3575530917/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-62253393/200000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6894270277/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4365914433/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3113101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3126131/1048576) := imul_nn (3113101/1048576) (3126131/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6093/2048) (6515/1048576) (by norm_num) hx14
  have hc14 : (-1974402777/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2462807423/2500000000) := cos_encl2 _ (6093/2048) (isub (-1974402777/2000000000) (-2462807423/2500000000) (imul_py (-2465429241/2500000000) (-9861526613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10296921/10000000000) (10296921/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (199495463/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (859270551/5000000000) := sin_encl2 _ (6093/2048) (iadd (199495463/1250000000) (859270551/5000000000) (imul_nn (207154551/1250000000) (828634199/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-478693/78125000) (478693/78125000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2531825629/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2500580651/10000000000) := imul_px (-2531825629/10000000000) (-2500580651/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (101277609/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (110186393/2500000000) := imul_nn (101277609/2500000000) (110186393/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-3053678273/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5613250301/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34876461821/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8842015259/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3194191/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3207857/1048576) := imul_nn (3194191/1048576) (3207857/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1563/512) (6833/1048576) (by norm_num) hx15
  have hc15 : (-9966329797/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4977276361/5000000000) := cos_encl2 _ (1563/512) (isub (-9966329797/10000000000) (-4977276361/5000000000) (imul_py (-4980273501/5000000000) (-9960335517/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1156559/2000000000) (1156559/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (205621897/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (952321377/10000000000) := sin_encl2 _ (1563/512) (iadd (205621897/2500000000) (952321377/10000000000) (imul_nn (887395061/10000000000) (55463369/625000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64907473/10000000000) (64907473/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-616670969/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-243784077/1000000000) := imul_px (-616670969/2500000000) (-243784077/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (100712399/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (23570119/1000000000) := imul_nn (100712399/5000000000) (23570119/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4287020211/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8051091071/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35077886619/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17801881113/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3270317/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3284307/1048576) := imul_nn (3270317/1048576) (3284307/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6401/2048) (6995/1048576) (by norm_num) hx16
  have hc16 : (-9999777543/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2499351631/2500000000) := cos_encl2 _ (6401/2048) (isub (-9999777543/10000000000) (-2499351631/2500000000) (imul_py (-4999351637/5000000000) (-9998480793/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1074269/10000000000) (1074269/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (94332309/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7116801/312500000) := sin_encl2 _ (6401/2048) (iadd (94332309/10000000000) (7116801/312500000) (imul_nn (80516589/5000000000) (161036763/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66700869/10000000000) (66700869/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2393956573/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-236760411/1000000000) := imul_px (-2393956573/10000000000) (-236760411/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (446799/200000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (54520613/10000000000) := imul_nn (446799/200000000) (54520613/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2193599399/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-10418695181/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35100226569/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (35658282839/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (100117149/200000000) (1062524709/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (3948775489/1000000000) (8056543279/2000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2393956573/625000000) (-236760411/62500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1547576793/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (385683709/500000000) := iadd (1547576793/2500000000) (385683709/500000000) (iadd (2224680617/500000000) (2279766997/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6195204553/5000000000) (-5860516039/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-17271980751/10000000000) (-263508781/156250000) hM hI16 (by norm_num)
  have f3 := icmul (446799/12500000) (54520613/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (360182307/1000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5193509473/10000000000) := isub (360182307/1000000000) (5193509473/10000000000) (isub (2237076439/5000000000) (5550948673/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1547576793/2500000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (360182307/1000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (33/64) (133/256) (723/640) (2008241/8388608) (1547576793/2500000000) (360182307/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4931013829/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (992395889/2000000000) := imul_nn (4931013829/10000000000) (992395889/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4890127781/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4921128973/10000000000) := imul_nn (4890127781/10000000000) (4921128973/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14931013829/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2992395889/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4890127781/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4921128973/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1821748107/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1859584183/10000000000) := imul_nn (1821748107/10000000000) (1859584183/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1328338193/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2673292491/5000000000) := imul_nn (1328338193/2500000000) (2673292491/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1047047621/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4205390907/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10203480553/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2053542791/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (5324829/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (54578753/10000000000) := imul_nn (5324829/2500000000) (54578753/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (967969689/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4866418449/10000000000) := imul_nn (967969689/2000000000) (4866418449/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4193515313/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16876142381/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7521664499/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3783533101/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-530830481/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-204587513/2000000000) := imul_px (-530830481/5000000000) (-204587513/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4175359549/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (52621831/125000000) := imul_nn (4175359549/10000000000) (52621831/125000000) hp5 hs5 (by norm_num)
  have hS5 : (1571240029/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (990825301/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19218688547/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4835969721/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-431787559/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1684827947/10000000000) := imul_px (-431787559/2500000000) (-1684827947/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3518876381/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (889579401/2500000000) := imul_nn (3518876381/10000000000) (889579401/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (6992625027/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14168376869/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (88818613/39062500) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2862774561/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-534279889/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2093351967/10000000000) := imul_px (-534279889/2500000000) (-2093351967/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (730669009/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (296496507/1000000000) := imul_nn (730669009/2500000000) (296496507/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (5924065249/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6037512451/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6415060241/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12933580779/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2383483977/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-73145377/312500000) := imul_px (-2383483977/10000000000) (-73145377/312500000) hp8 hc8 (by norm_num)
  have hi8 : (479573053/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (12203021/50000000) := imul_nn (479573053/2000000000) (12203021/50000000) hp8 hs8 (by norm_num)
  have hS8 : (9464646521/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4867186419/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28058106229/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14153882879/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2523962091/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2482153157/10000000000) := imul_px (-2523962091/10000000000) (-2482153157/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1939558747/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1982316557/10000000000) := imul_nn (1939558747/10000000000) (1982316557/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (694068443/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7252219681/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1874854061/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6058016463/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-324058613/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2552107117/10000000000) := imul_px (-324058613/1250000000) (-2552107117/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (24084809/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (316759251/2000000000) := imul_nn (24084809/156250000) (316759251/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2174107763/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1175028141/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1971193297/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3187387857/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2612011911/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-514740737/2000000000) := imul_px (-2612011911/10000000000) (-514740737/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1195263317/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (61823951/500000000) := imul_nn (1195263317/10000000000) (61823951/500000000) hp11 hs11 (by norm_num)
  have hS11 : (347240723/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2126408879/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32734356069/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3311035759/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12 : (2931159/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2943529/1048576) := imul_nn (2931159/1048576) (2943529/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5737/2048) (6185/1048576) (by norm_num) hx12
  have hc12 : (-1889231443/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1881323197/2000000000) := cos_encl2 _ (5737/2048) (isub (-1889231443/2000000000) (-1881323197/2000000000) (imul_py (-589154287/625000000) (-294572019/312500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19688623/10000000000) (19688623/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (656451427/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (678703759/2000000000) := sin_encl2 _ (5737/2048) (iadd (656451427/2000000000) (678703759/2000000000) (imul_nn (3337858931/10000000000) (3337916999/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-13900449/2500000000) (13900449/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1298843971/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-512364717/2000000000) := imul_px (-1298843971/5000000000) (-512364717/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (446949453/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (116651971/1250000000) := imul_nn (446949453/5000000000) (116651971/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-861484327/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-217707353/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1345130199/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17021786679/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13 : (3025737/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3038391/1048576) := imul_nn (3025737/1048576) (3038391/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2961/1024) (6327/1048576) (by norm_num) hx13
  have hc13 : (-9704073839/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1934808459/2000000000) := cos_encl2 _ (2961/1024) (isub (-9704073839/10000000000) (-1934808459/2000000000) (imul_py (-4844573129/5000000000) (-2422242469/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-14927581/10000000000) (14927581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2415444921/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (633104147/2500000000) := sin_encl2 _ (2961/1024) (iadd (2415444921/10000000000) (633104147/2500000000) (imul_nn (618477059/2500000000) (2473953273/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11692663/2000000000) (11692663/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2559917569/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-631637721/2500000000) := imul_px (-2559917569/10000000000) (-631637721/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (63083707/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (668047031/10000000000) := imul_nn (63083707/1000000000) (668047031/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-427675237/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-296196559/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6851818409/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34711620389/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp69 rp70 h1 h2
  have hx14 : (3113101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3126131/1048576) := imul_nn (3113101/1048576) (3126131/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6093/2048) (6515/1048576) (by norm_num) hx14
  have hc14 : (-1974402777/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2462807423/2500000000) := cos_encl2 _ (6093/2048) (isub (-1974402777/2000000000) (-2462807423/2500000000) (imul_py (-2465429241/2500000000) (-9861526613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10296921/10000000000) (10296921/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (199495463/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (859270551/5000000000) := sin_encl2 _ (6093/2048) (iadd (199495463/1250000000) (859270551/5000000000) (imul_nn (207154551/1250000000) (828634199/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-478693/78125000) (478693/78125000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-313232417/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2474935019/10000000000) := imul_px (-313232417/1250000000) (-2474935019/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (16038227/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (87245061/2000000000) := imul_nn (16038227/400000000) (87245061/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-370453827/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5436900609/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (866501193/250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (17573922847/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (1295511473/5000000000) (711965949/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (7798510737/2000000000) (39706081933/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-2192626919/625000000) (-17324545133/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6501545927/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (7904855463/10000000000) := iadd (6501545927/10000000000) (7904855463/10000000000) (iadd (41583576631/10000000000) (42553945729/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1673988231/2500000000) (-1223302637/2000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-8443720743/5000000000) (-16517678991/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (112267589/200000000) (610715427/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3714571797/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5157548851/10000000000) := isub (3714571797/10000000000) (5157548851/10000000000) (isub (9821726067/10000000000) (10770928301/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6501545927/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3714571797/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (133/256) (67/128) (723/640) (4258639/16777216) (6501545927/10000000000) (3714571797/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2464164877/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4957802393/10000000000) := imul_nn (2464164877/5000000000) (4957802393/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2460557137/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4950590867/10000000000) := imul_nn (2460557137/5000000000) (4950590867/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7464164877/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14957802393/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2460557137/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4950590867/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1802024623/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (367516251/2000000000) := imul_nn (1802024623/10000000000) (367516251/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2673259609/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5378967403/10000000000) := imul_nn (2673259609/5000000000) (5378967403/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16730354377/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (524855739/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2566908373/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1032955827/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-2197401/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (11540263/5000000000) := imul_px (-2197401/2500000000) (11540263/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4866380191/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2446439949/5000000000) := imul_nn (4866380191/10000000000) (2446439949/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16721564773/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8409232087/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15134013683/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1902804771/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1099690887/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-529900549/5000000000) := imul_px (-1099690887/10000000000) (-529900549/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (838740301/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (264293547/625000000) := imul_nn (838740301/2000000000) (264293547/625000000) hp5 hs5 (by norm_num)
  have hS5 : (7810936943/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3939665769/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4831928797/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (486278373/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1768546723/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-53951047/312500000) := imul_px (-1768546723/10000000000) (-53951047/312500000) hp6 hc6 (by norm_num)
  have hi6 : (882319819/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3568858257/10000000000) := imul_nn (882319819/2500000000) (3568858257/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13853327163/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3508057393/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (714281077/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23019993177/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-54489833/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2135133421/10000000000) := imul_px (-54489833/250000000) (-2135133421/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1462978297/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2968916353/10000000000) := imul_nn (1462978297/5000000000) (2968916353/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11673733843/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11897096151/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12891475529/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2598890953/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1213310381/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1191725617/5000000000) := imul_px (-1213310381/5000000000) (-1191725617/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1197009733/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1218585861/5000000000) := imul_nn (1197009733/5000000000) (1218585861/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (9247113081/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9513644917/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7044242631/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7106520313/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-320726877/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2523745021/10000000000) := imul_px (-320726877/1250000000) (-2523745021/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (482574343/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (394680803/2000000000) := imul_nn (482574343/2500000000) (394680803/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1336259613/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (873737487/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3763408487/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30399485267/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2632680103/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2591949449/10000000000) := imul_px (-2632680103/10000000000) (-2591949449/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1527282623/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1570236169/10000000000) := imul_nn (1527282623/10000000000) (1570236169/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2024308981/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4397950447/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31634550519/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7992430359/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2650115601/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-130581731/500000000) := imul_px (-2650115601/10000000000) (-130581731/500000000) hp11 hc11 (by norm_num)
  have hi11 : (1177077573/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (304652873/2500000000) := imul_nn (1177077573/10000000000) (304652873/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1398502361/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1786315827/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8202907023/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (259283851/78125000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2633462969/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2597633083/10000000000) := imul_px (-2633462969/10000000000) (-2597633083/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (34891983/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (227864593/2500000000) := imul_nn (34891983/400000000) (227864593/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-38592519/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-101414657/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33683927667/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (340997913/100000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (379793/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (381423/131072) := imul_nn (379793/131072) (381423/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5947/2048) (815/131072) (by norm_num) hx13
  have hc13 : (-9733269617/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4851894497/5000000000) := cos_encl2 _ (5947/2048) (isub (-9733269617/10000000000) (-4851894497/5000000000) (imul_py (-2429655811/2500000000) (-9718435367/10000000000) pt82.1 hd13.1 (by norm_num)) (imul_px (-14646373/10000000000) (14646373/10000000000) pt82.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (286877583/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (483185231/2000000000) := sin_encl2 _ (5947/2048) (iadd (286877583/1250000000) (483185231/2000000000) (imul_nn (2355450641/10000000000) (1177748089/5000000000) pt82.2 hd13.1 (by norm_num)) (imul_nx (-60429977/10000000000) (60429977/10000000000) pt82.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2593474243/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-511967907/2000000000) := imul_px (-2593474243/10000000000) (-511967907/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (15135543/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (643734583/10000000000) := imul_nn (15135543/250000000) (643734583/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3828434851/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3371156791/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34289349387/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34743525883/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1562865/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1569551/524288) := imul_nn (1562865/524288) (1569551/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3059/1024) (3343/524288) (by norm_num) hx14
  have hc14 : (-989101087/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9871212343/10000000000) := cos_encl2 _ (3059/1024) (isub (-989101087/1000000000) (-9871212343/10000000000) (imul_py (-4940606021/5000000000) (-9881011171/10000000000) pt83.1 hd14.1 (by norm_num)) (imul_px (-2449707/2500000000) (2449707/2500000000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1473729143/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (399942717/2500000000) := sin_encl2 _ (3059/1024) (iadd (1473729143/10000000000) (399942717/2500000000) (imul_nn (307346877/2000000000) (768382813/5000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-31502621/5000000000) (31502621/5000000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-253669769/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1252826467/5000000000) := imul_px (-253669769/1000000000) (-1252826467/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (374083103/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (410285169/10000000000) := imul_nn (374083103/10000000000) (410285169/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6365132541/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-235072389/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3466343249/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8788452763/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (200469/65536) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (201323/65536) := imul_nn (200469/65536) (201323/65536) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3139/1024) (427/65536) (by norm_num) hx15
  have hc15 : (-2493991909/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9965840781/10000000000) := cos_encl2 _ (3139/1024) (isub (-2493991909/2500000000) (-9965840781/10000000000) (imul_py (-9971010031/10000000000) (-4985399193/5000000000) pt84.1 hd15.1 (by norm_num)) (imul_px (-991521/2000000000) (991521/2000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (347955617/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (412929839/5000000000) := sin_encl2 _ (3139/1024) (iadd (347955617/5000000000) (412929839/5000000000) (imul_nn (38043869/500000000) (190223383/2500000000) pt84.2 hd15.1 (by norm_num)) (imul_nx (-32483073/5000000000) (32483073/5000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1234534629/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1220302591/5000000000) := imul_px (-1234534629/5000000000) (-1220302591/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (8521331/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2044017/100000000) := imul_nn (8521331/500000000) (2044017/100000000) hp15 hs15 (by norm_num)
  have hS15 : (-8834201799/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8317414907/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3483385911/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (2209888297/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1642153/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1648983/524288) := imul_nn (1642153/524288) (1648983/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1607/512) (3415/524288) (by norm_num) hx16
  have hc16 : (-5000073797/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9999554963/10000000000) := cos_encl2 _ (1607/512) (isub (-5000073797/5000000000) (-9999554963/10000000000) (imul_py (-4999978673/5000000000) (-9999745211/10000000000) pt85.1 hd16.1 (by norm_num)) (imul_px (-23781/1250000000) (23781/1250000000) pt85.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-17964277/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (94343423/10000000000) := sin_encl2 _ (1607/512) (iadd (-17964277/5000000000) (94343423/10000000000) (imul_nn (7301781/2500000000) (5841549/2000000000) pt85.2 hd16.1 (by norm_num)) (imul_nx (-32567839/5000000000) (32567839/5000000000) pt85.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2394045163/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-592028227/2500000000) := imul_px (-2394045163/10000000000) (-592028227/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-2150333/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (22585909/10000000000) := imul_px (-2150333/2500000000) (22585909/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5614123481/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2137105563/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17412628889/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (35380798661/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (320878887/625000000) (5438682123/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (9835414599/2500000000) (20067546741/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2394045163/625000000) (-592028227/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (308549899/500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (7683969077/10000000000) := iadd (308549899/500000000) (7683969077/10000000000) (iadd (11118930147/2500000000) (9114755121/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1592130331/1250000000) (-12071307203/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-1071098397/625000000) (-16732448073/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-2150333/156250000) (22585909/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3634030881/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5203888461/10000000000) := isub (3634030881/10000000000) (5203888461/10000000000) (isub (159816217/400000000) (5066267149/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (308549899/500000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3634030881/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (33/64) (133/256) (363/320) (2008241/8388608) (308549899/500000000) (3634030881/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2457501977/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4944396401/10000000000) := imul_nn (2457501977/5000000000) (4944396401/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (306737999/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (617150547/1250000000) := imul_nn (306737999/625000000) (617150547/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7457501977/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14944396401/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (306737999/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (617150547/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (44857701/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1829712147/10000000000) := imul_nn (44857701/250000000) (1829712147/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2661812247/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (669491619/1250000000) := imul_nn (2661812247/5000000000) (669491619/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8354655997/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4193527137/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5115716239/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (643321083/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-4371067/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (22955877/10000000000) := imul_px (-4371067/5000000000) (22955877/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (75626547/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4866455273/10000000000) := imul_nn (75626547/156250000) (4866455273/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (835028493/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (671882577/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7535765743/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15159592601/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-17074983/156250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-526579603/5000000000) := imul_px (-17074983/156250000) (-526579603/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1041854777/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2101097347/5000000000) := imul_nn (1041854777/2500000000) (2101097347/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3901942737/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15743905219/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9619475297/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3872357459/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-878105919/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-68575683/400000000) := imul_px (-878105919/5000000000) (-68575683/400000000) hp6 hc6 (by norm_num)
  have hi6 : (1752331731/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (177198347/500000000) := imul_nn (1752331731/5000000000) (177198347/500000000) hp6 hs6 (by norm_num)
  have hS6 : (1385155911/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1753689143/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2842951757/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4581150847/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1081544293/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2118965089/10000000000) := imul_px (-1081544293/5000000000) (-2118965089/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2903799741/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (736608639/2500000000) := imul_nn (2903799741/10000000000) (736608639/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2922117631/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2382109611/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25647413797/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25852188791/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2406989359/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-472833911/2000000000) := imul_px (-2406989359/10000000000) (-472833911/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2374652293/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2417454961/10000000000) := imul_nn (2374652293/10000000000) (2417454961/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1856296233/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (19092757/20000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2802206609/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3533705469/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1271943487/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2502176653/10000000000) := imul_px (-1271943487/5000000000) (-2502176653/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (239225089/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1956538853/10000000000) := imul_nn (239225089/1250000000) (1956538853/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6737594191/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7044201847/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14967933401/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6045236521/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-326138323/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2568740953/10000000000) := imul_px (-326138323/1250000000) (-2568740953/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (378401807/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (194521997/1250000000) := imul_nn (378401807/2500000000) (194521997/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (4128487607/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2237730447/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3144947403/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31782358581/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-656352053/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-646821557/2500000000) := imul_px (-656352053/2500000000) (-646821557/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1166103623/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1207250211/10000000000) := imul_nn (1166103623/10000000000) (1207250211/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (300615879/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (944087333/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32615577653/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4123701099/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1304012227/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-643135203/2500000000) := imul_px (-1304012227/5000000000) (-643135203/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (863873451/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (902653939/10000000000) := imul_nn (863873451/10000000000) (902653939/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1104945059/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-342183073/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1046232847/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33892262731/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13 : (379793/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (381423/131072) := imul_nn (379793/131072) (381423/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5947/2048) (815/131072) (by norm_num) hx13
  have hc13 : (-9733269617/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4851894497/5000000000) := cos_encl2 _ (5947/2048) (isub (-9733269617/10000000000) (-4851894497/5000000000) (imul_py (-2429655811/2500000000) (-9718435367/10000000000) pt82.1 hd13.1 (by norm_num)) (imul_px (-14646373/10000000000) (14646373/10000000000) pt82.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (286877583/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (483185231/2000000000) := sin_encl2 _ (5947/2048) (iadd (286877583/1250000000) (483185231/2000000000) (imul_nn (2355450641/10000000000) (1177748089/5000000000) pt82.2 hd13.1 (by norm_num)) (imul_nx (-60429977/10000000000) (60429977/10000000000) pt82.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-641904841/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-633579943/2500000000) := imul_px (-641904841/2500000000) (-633579943/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (5993861/100000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (637317061/10000000000) := imul_nn (5993861/100000000) (637317061/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3672564423/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1609342959/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8519709301/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2158098737/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp69 rp70 h1 h2
  have hx14 : (1562865/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1569551/524288) := imul_nn (1562865/524288) (1569551/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3059/1024) (3343/524288) (by norm_num) hx14
  have hc14 : (-989101087/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9871212343/10000000000) := cos_encl2 _ (3059/1024) (isub (-989101087/1000000000) (-9871212343/10000000000) (imul_py (-4940606021/5000000000) (-9881011171/10000000000) pt83.1 hd14.1 (by norm_num)) (imul_px (-2449707/2500000000) (2449707/2500000000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1473729143/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (399942717/2500000000) := sin_encl2 _ (3059/1024) (iadd (1473729143/10000000000) (399942717/2500000000) (imul_nn (307346877/2000000000) (768382813/5000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-31502621/5000000000) (31502621/5000000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2510681429/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2479955281/10000000000) := imul_px (-2510681429/10000000000) (-2479955281/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (74049311/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (406077303/10000000000) := imul_nn (74049311/2000000000) (406077303/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1545811463/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5698641199/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34449083759/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6987131419/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15 : (200469/65536) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (201323/65536) := imul_nn (200469/65536) (201323/65536) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3139/1024) (427/65536) (by norm_num) hx15
  have hc15 : (-2493991909/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9965840781/10000000000) := cos_encl2 _ (3139/1024) (isub (-2493991909/2500000000) (-9965840781/10000000000) (imul_py (-9971010031/10000000000) (-4985399193/5000000000) pt84.1 hd15.1 (by norm_num)) (imul_px (-991521/2000000000) (991521/2000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (347955617/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (412929839/5000000000) := sin_encl2 _ (3139/1024) (iadd (347955617/5000000000) (412929839/5000000000) (imul_nn (38043869/500000000) (190223383/2500000000) pt84.2 hd15.1 (by norm_num)) (imul_nx (-32483073/5000000000) (32483073/5000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1221544097/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2414923737/10000000000) := imul_px (-1221544097/5000000000) (-2414923737/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (168633293/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (10112543/500000000) := imul_nn (168633293/10000000000) (10112543/500000000) hp15 hs15 (by norm_num)
  have hS15 : (-4313167023/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1014195617/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8654429263/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7027581591/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (3866620789/10000000000) (4144683937/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (4888400279/1250000000) (39859564337/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-3664632291/1000000000) (-7244771211/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6327500111/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (7780392219/10000000000) := iadd (6327500111/10000000000) (7780392219/10000000000) (iadd (42973823021/10000000000) (22002124137/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2446374421/2500000000) (-1145724111/1250000000) hT hS15 (by norm_num)
  have f2 := imul_py (-16882666713/10000000000) (-8248752891/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (505899879/2000000000) (30337629/100000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1839122599/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (518737443/1000000000) := isub (1839122599/5000000000) (518737443/1000000000) (isub (3356004049/5000000000) (308674953/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6327500111/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1839122599/5000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (133/256) (67/128) (363/320) (513587/2097152) (6327500111/10000000000) (1839122599/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1229420133/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (989712533/2000000000) := imul_nn (1229420133/2500000000) (989712533/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2438452519/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4907822649/10000000000) := imul_nn (2438452519/5000000000) (4907822649/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3729420133/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2989712533/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2438452519/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4907822649/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp90 rp91 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (906973451/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (14812969/80000000) := imul_nn (906973451/5000000000) (14812969/80000000) hp3 hc3 (by norm_num)
  have hi3 : (1058119919/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1330922497/2500000000) := imul_nn (1058119919/2000000000) (1330922497/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8365813717/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1680018379/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10167504633/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10231512637/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (662009/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (27141999/5000000000) := imul_nn (662009/312500000) (27141999/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (601713809/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (193605483/400000000) := imul_nn (601713809/1250000000) (193605483/400000000) hp4 hs4 (by norm_num)
  have hS4 : (8376405861/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4213616947/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2996243021/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (941978107/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp94 rp95 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-527503709/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1016526619/10000000000) := imul_px (-527503709/5000000000) (-1016526619/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4149191771/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (836672709/2000000000) := imul_nn (4149191771/10000000000) (836672709/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (981112769/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15837941169/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4782601719/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19255013257/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp96 rp97 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-857551909/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-167307703/1000000000) := imul_px (-857551909/5000000000) (-167307703/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1747166901/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1766749637/5000000000) := imul_nn (1747166901/5000000000) (1766749637/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (6991350243/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14164864139/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11312370339/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22788512531/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp98 rp99 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2120936197/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-41550007/200000000) := imul_px (-2120936197/10000000000) (-41550007/200000000) hp7 hc7 (by norm_num)
  have hi7 : (2900544477/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1471256421/5000000000) := imul_nn (2900544477/10000000000) (1471256421/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11861764289/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12087363789/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5105057031/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25731025373/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp100 rp101 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2364202051/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1160858157/5000000000) := imul_px (-2364202051/10000000000) (-1160858157/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2378466663/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1210430091/5000000000) := imul_nn (2378466663/10000000000) (1210430091/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (4748781119/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (390625899/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13951875909/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5630377111/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2502391887/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1230470051/5000000000) := imul_px (-2502391887/10000000000) (-1230470051/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1922982829/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1965375347/10000000000) := imul_nn (1922982829/10000000000) (1965375347/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6995170351/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7304707373/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29826734647/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15058630451/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp104 rp105 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2569255779/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1264627519/5000000000) := imul_px (-2569255779/10000000000) (-1264627519/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (763812761/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1569614847/10000000000) := imul_nn (763812761/5000000000) (1569614847/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1106478643/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (955090467/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31354360169/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31686875749/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp106 rp107 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2587660027/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2549709159/10000000000) := imul_px (-2587660027/10000000000) (-2549709159/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (118411993/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (15311891/125000000) := imul_nn (118411993/1000000000) (15311891/125000000) hp11 hs11 (by norm_num)
  have hS11 : (367650909/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (278217897/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32538480099/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32911827029/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp108 rp109 h1 h2
  have hx12 : (2931159/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2943529/1048576) := imul_nn (2931159/1048576) (2943529/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5737/2048) (6185/1048576) (by norm_num) hx12
  have hc12 : (-1889231443/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1881323197/2000000000) := cos_encl2 _ (5737/2048) (isub (-1889231443/2000000000) (-1881323197/2000000000) (imul_py (-589154287/625000000) (-294572019/312500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19688623/10000000000) (19688623/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (656451427/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (678703759/2000000000) := sin_encl2 _ (5737/2048) (iadd (656451427/2000000000) (678703759/2000000000) (imul_nn (3337858931/10000000000) (3337916999/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-13900449/2500000000) (13900449/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-80393599/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2537077501/10000000000) := imul_px (-80393599/312500000) (-2537077501/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (885264237/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (115525153/1250000000) := imul_nn (885264237/10000000000) (115525153/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-734340623/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-12453373/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2088984021/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33836028253/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp110 rp111 h1 h2
  have hx13 : (3025737/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3038391/1048576) := imul_nn (3025737/1048576) (3038391/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2961/1024) (6327/1048576) (by norm_num) hx13
  have hc13 : (-9704073839/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1934808459/2000000000) := cos_encl2 _ (2961/1024) (isub (-9704073839/10000000000) (-1934808459/2000000000) (imul_py (-4844573129/5000000000) (-2422242469/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-14927581/10000000000) (14927581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2415444921/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (633104147/2500000000) := sin_encl2 _ (2961/1024) (iadd (2415444921/10000000000) (633104147/2500000000) (imul_nn (618477059/2500000000) (2473953273/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11692663/2000000000) (11692663/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2534397057/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1250681243/5000000000) := imul_px (-2534397057/10000000000) (-1250681243/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (624547953/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (661387089/10000000000) := imul_nn (624547953/10000000000) (661387089/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-40859221/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2812696811/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34048292289/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17248707671/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (1329438727/10000000000) (1557757801/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (1532173153/400000000) (7794259779/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (-32947161741/10000000000) (-16258856159/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6686605811/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4005672189/5000000000) := iadd (6686605811/10000000000) (4005672189/5000000000) (iadd (309638809/78125000) (5066132087/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1846326049/5000000000) (-395535489/1250000000) hT hS13 (by norm_num)
  have f2 := imul_py (-16440174499/10000000000) (-2011642269/1250000000) hM hI13 (by norm_num)
  have f3 := icmul (8119123389/10000000000) (8598032157/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3802453897/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2578383599/5000000000) := isub (3802453897/10000000000) (2578383599/5000000000) (isub (6200243027/5000000000) (13275890587/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6686605811/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3802453897/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (67/128) (135/256) (723/640) (2190839/8388608) (6686605811/10000000000) (3802453897/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp112 rp113 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2452191783/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2467590961/5000000000) := imul_nn (2452191783/5000000000) (2467590961/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (194548733/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (978910413/2000000000) := imul_nn (194548733/400000000) (978910413/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7452191783/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7467590961/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (194548733/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (978910413/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp114 rp115 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (903089541/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1843691999/10000000000) := imul_nn (903089541/5000000000) (1843691999/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5267943791/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5300892557/10000000000) := imul_nn (5267943791/10000000000) (5300892557/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2088820331/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16778873921/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2532915529/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5097722311/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp116 rp117 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (21069881/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (53990833/10000000000) := imul_nn (21069881/10000000000) (53990833/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4787713753/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4813997559/10000000000) := imul_nn (4787713753/10000000000) (4813997559/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16731632529/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8416432377/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14919375869/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15009442181/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp118 rp119 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1048395489/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-505077941/5000000000) := imul_px (-1048395489/10000000000) (-505077941/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (257699257/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4157145623/10000000000) := imul_nn (257699257/625000000) (4157145623/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (196040463/125000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1977838609/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19042563981/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4791646951/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp120 rp121 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1703141749/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-415351987/2500000000) := imul_px (-1703141749/10000000000) (-415351987/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (173498107/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (140354189/400000000) := imul_nn (173498107/500000000) (140354189/400000000) hp6 hs6 (by norm_num)
  have hS6 : (13980095291/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3540325231/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22512526121/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22675442529/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-420975143/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2061768629/10000000000) := imul_px (-420975143/2000000000) (-2061768629/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (575716063/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (292023109/1000000000) := imul_nn (575716063/2000000000) (292023109/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1484402447/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2419906459/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6347776609/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25595673619/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp124 rp125 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2345075799/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2302933859/10000000000) := imul_px (-2345075799/10000000000) (-2302933859/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2359225103/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (240127557/1000000000) := imul_nn (2359225103/10000000000) (240127557/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (9530143777/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2449149609/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27750331539/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27996949189/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp126 rp127 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-38765717/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2439908359/10000000000) := imul_px (-38765717/156250000) (-2439908359/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1906548589/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (194857881/1000000000) := imul_nn (1906548589/10000000000) (194857881/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (7049137889/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7356690077/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28961797/9765625) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29945527999/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp128 rp129 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-254625017/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1253303783/5000000000) := imul_px (-254625017/1000000000) (-1253303783/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (47310839/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (311112043/2000000000) := imul_nn (47310839/312500000) (311112043/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (4502887719/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4850082511/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (974088343/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15750544107/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp130 rp131 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-640883853/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1262968993/5000000000) := imul_px (-640883853/2500000000) (-1262968993/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1173080271/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (9708249/80000000) := imul_nn (1173080271/10000000000) (9708249/80000000) hp11 hs11 (by norm_num)
  have hS11 : (1939352307/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (92965781/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32343907247/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32714619339/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp132 rp133 h1 h2
  have hx12 : (2931159/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2943529/1048576) := imul_nn (2931159/1048576) (2943529/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5737/2048) (6185/1048576) (by norm_num) hx12
  have hc12 : (-1889231443/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1881323197/2000000000) := cos_encl2 _ (5737/2048) (isub (-1889231443/2000000000) (-1881323197/2000000000) (imul_py (-589154287/625000000) (-294572019/312500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19688623/10000000000) (19688623/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (656451427/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (678703759/2000000000) := sin_encl2 _ (5737/2048) (iadd (656451427/2000000000) (678703759/2000000000) (imul_nn (3337858931/10000000000) (3337916999/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-13900449/2500000000) (13900449/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1273872531/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-314071213/1250000000) := imul_px (-1273872531/5000000000) (-314071213/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (175342543/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (457636929/5000000000) := imul_nn (175342543/2000000000) (457636929/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-121678551/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-188425179/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16610309981/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33629893197/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (44162151/5000000000) (287560639/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (37373197457/10000000000) (37991269971/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3821617593/1250000000) (-942213639/312500000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (1377716203/2000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (4063997081/5000000000) := iadd (1377716203/2000000000) (4063997081/5000000000) (iadd (37461521759/10000000000) (3827883061/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-687293691/10000000000) (-105989163/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-15895379207/10000000000) (-15572165607/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (526027629/500000000) (1372910787/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (195079281/500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5162848301/10000000000) := isub (195079281/500000000) (5162848301/10000000000) (isub (3721217979/2500000000) (15683400881/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1377716203/2000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (195079281/500000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (135/256) (17/32) (723/640) (2262511/8388608) (1377716203/2000000000) (195079281/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4901713947/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1232756791/2500000000) := imul_nn (4901713947/10000000000) (1232756791/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (978907487/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (984770917/2000000000) := imul_nn (978907487/2000000000) (984770917/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14901713947/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3732756791/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (978907487/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (984770917/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp90 rp91 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (89331217/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (910938503/5000000000) := imul_nn (89331217/500000000) (910938503/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5300827331/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5332997929/10000000000) := imul_nn (5300827331/10000000000) (5332997929/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16688338287/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1675290417/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5097682383/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5128426257/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-4347461/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (11415951/5000000000) := imul_px (-4347461/5000000000) (11415951/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2406979841/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (48401737/100000000) := imul_nn (2406979841/5000000000) (48401737/100000000) hp4 hs4 (by norm_num)
  have hS4 : (3335928673/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2096967009/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (469041389/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7548513107/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp94 rp95 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-67871889/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-130819857/1250000000) := imul_px (-67871889/625000000) (-130819857/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (828260219/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4175859087/10000000000) := imul_nn (828260219/2000000000) (4175859087/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15593693141/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (122884197/78125000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19150625543/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19272885301/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp96 rp97 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-871981361/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-851217481/5000000000) := imul_px (-871981361/5000000000) (-851217481/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3480220011/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1759624351/5000000000) := imul_nn (3480220011/10000000000) (1759624351/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (13849730419/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7013371127/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11315422777/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22792134003/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp98 rp99 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-67084643/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-13143247/62500000) := imul_px (-67084643/312500000) (-13143247/62500000) hp7 hc7 (by norm_num)
  have hi7 : (36022639/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2924122651/10000000000) := imul_nn (36022639/125000000) (2924122651/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11703021843/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5961911367/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12756328337/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12858128327/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp100 rp101 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1193758639/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-46900871/200000000) := imul_px (-1193758639/5000000000) (-46900871/200000000) hp8 hc8 (by norm_num)
  have hi8 : (1177720741/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (299737277/1250000000) := imul_nn (1177720741/5000000000) (299737277/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (1863100913/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (598673699/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6967024539/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2811415487/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2522146489/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-310099059/1250000000) := imul_px (-2522146489/10000000000) (-310099059/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (29647577/156250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (242477243/1250000000) := imul_nn (29647577/156250000) (242477243/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (1698339519/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (887248339/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7441385771/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15026986407/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp104 rp105 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-517148897/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2545739931/10000000000) := imul_px (-517148897/2000000000) (-2545739931/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (300010817/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1542241881/10000000000) := imul_nn (300010817/2000000000) (1542241881/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4207613591/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4552246781/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31265597169/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6319242939/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp106 rp107 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2600931433/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-160197817/625000000) := imul_px (-2600931433/10000000000) (-160197817/625000000) hp11 hc11 (by norm_num)
  have hi11 : (115523209/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (298998743/2500000000) := imul_nn (115523209/1000000000) (298998743/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (803341079/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1989081709/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32420829259/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32792209667/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp108 rp109 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-322853979/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-636922801/2500000000) := imul_px (-322853979/1250000000) (-636922801/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (171105763/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (893934611/10000000000) := imul_nn (171105763/2000000000) (893934611/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-488074837/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-111721899/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16638179037/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16843072139/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp110 rp111 h1 h2
  have hx13 : (379793/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (381423/131072) := imul_nn (379793/131072) (381423/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5947/2048) (815/131072) (by norm_num) hx13
  have hc13 : (-9733269617/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4851894497/5000000000) := cos_encl2 _ (5947/2048) (isub (-9733269617/10000000000) (-4851894497/5000000000) (imul_py (-2429655811/2500000000) (-9718435367/10000000000) pt82.1 hd13.1 (by norm_num)) (imul_px (-14646373/10000000000) (14646373/10000000000) pt82.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (286877583/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (483185231/2000000000) := sin_encl2 _ (5947/2048) (iadd (286877583/1250000000) (483185231/2000000000) (imul_nn (2355450641/10000000000) (1177748089/5000000000) pt82.2 hd13.1 (by norm_num)) (imul_nx (-60429977/10000000000) (60429977/10000000000) pt82.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2542022071/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1254526961/5000000000) := imul_px (-2542022071/10000000000) (-1254526961/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (593410533/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (315481737/5000000000) := imul_nn (593410533/10000000000) (315481737/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-703634349/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3067663417/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33869768607/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4289638469/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (724975143/5000000000) (1676628723/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (38262254223/10000000000) (38928469107/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-33046286923/10000000000) (-16308850493/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3332958793/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1996849211/2500000000) := iadd (3332958793/5000000000) (1996849211/2500000000) (iadd (39712204509/10000000000) (4060509783/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1995463037/5000000000) (-433187627/1250000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2044280833/1250000000) (-8004378909/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (7714336929/10000000000) (4101262581/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1907653291/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5174408719/10000000000) := isub (1907653291/5000000000) (5174408719/10000000000) (isub (187778621/156250000) (805546603/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3332958793/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1907653291/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (67/128) (135/256) (363/320) (2190839/8388608) (3332958793/5000000000) (1907653291/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp112 rp113 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2444230077/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4917693837/10000000000) := imul_nn (2444230077/5000000000) (4917693837/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2440651523/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1227635163/2500000000) := imul_nn (2440651523/5000000000) (1227635163/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7444230077/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14917693837/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2440651523/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1227635163/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp114 rp115 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1778973523/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (453518813/2500000000) := imul_nn (1778973523/10000000000) (453518813/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5278127729/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5310160639/10000000000) := imul_nn (5278127729/10000000000) (5310160639/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16667433677/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16731769089/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (406377231/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10220701291/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp116 rp117 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-2161991/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (22708597/10000000000) := imul_px (-2161991/2500000000) (22708597/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4787961617/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4814033987/10000000000) := imul_nn (4787961617/10000000000) (4814033987/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16658785713/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8377238843/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1868424049/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7517367639/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp118 rp119 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1079144371/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1039999901/10000000000) := imul_px (-1079144371/10000000000) (-1039999901/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (514418361/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4149688197/10000000000) := imul_nn (514418361/1250000000) (4149688197/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7789820671/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3142895557/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (238284241/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (767376939/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp120 rp121 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-108237461/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1690561119/10000000000) := imul_px (-108237461/625000000) (-1690561119/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (863986697/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (436837943/1250000000) := imul_nn (863986697/2500000000) (436837943/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (6923920983/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7011958333/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5629671517/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22679127019/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-266306617/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1043497657/5000000000) := imul_px (-266306617/1250000000) (-1043497657/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1429994407/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (580396031/2000000000) := imul_nn (1429994407/5000000000) (580396031/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1171738903/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1492115169/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12689337441/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12790553587/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp124 rp125 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-296025301/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-116303619/500000000) := imul_px (-296025301/1250000000) (-116303619/500000000) hp8 hc8 (by norm_num)
  have hi8 : (1168193097/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (594624841/2500000000) := imul_nn (1168193097/5000000000) (594624841/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (4674593311/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2402712243/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6928765269/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13979803269/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp126 rp127 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1250295831/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2459591067/10000000000) := imul_px (-1250295831/5000000000) (-2459591067/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1881228941/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (961619913/5000000000) := imul_nn (1881228941/10000000000) (961619913/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (85607437/125000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1430251581/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29596290017/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7470711591/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp128 rp129 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2562591233/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-50458897/200000000) := imul_px (-2562591233/10000000000) (-50458897/200000000) hp10 hc10 (by norm_num)
  have hi10 : (1486622291/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (47763511/312500000) := imul_nn (1486622291/10000000000) (47763511/312500000) hp10 hs10 (by norm_num)
  have hS10 : (4286003727/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (925662611/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7770728077/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7852819679/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp130 rp131 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-257668309/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-79352139/312500000) := imul_px (-257668309/1000000000) (-79352139/312500000) hp11 hc11 (by norm_num)
  have hi11 : (228892351/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (148105597/1250000000) := imul_nn (228892351/2000000000) (148105597/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1709320637/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2089044607/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32227374063/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8149030873/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp132 rp133 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-511576569/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2523080881/10000000000) := imul_px (-511576569/2000000000) (-2523080881/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (847264533/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (885299607/10000000000) := imul_nn (847264533/10000000000) (885299607/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-26517569/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-217018137/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8268659649/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33481423099/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (203454503/10000000000) (50134779/1250000000) hM hS12 (by norm_num)
  have e2 := imul_nn (9341001447/2500000000) (2373780583/625000000) hT hI12 (by norm_num)
  have e3 := icmul (-1534729707/500000000) (-7569242643/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6872866151/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (2026149247/2500000000) := iadd (6872866151/10000000000) (2026149247/2500000000) (iadd (37567460291/10000000000) (959539189/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-192517551/2000000000) (-490325353/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-15825203887/10000000000) (-15503736841/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (2541793599/2500000000) (2655898821/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1958776901/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2583852069/5000000000) := isub (1958776901/5000000000) (2583852069/5000000000) (isub (7270574543/5000000000) (7667439267/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6872866151/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1958776901/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (135/256) (17/32) (363/320) (2262511/8388608) (6872866151/10000000000) (1958776901/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (9/8) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (723/640) with g2 | g2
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
    rcases le_total t (723/640) with g5 | g5
    · 
      rcases le_total σ (135/256) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (135/256) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (9/8) ≤ |s.im| → |s.im| ≤ (363/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c63
end EM

#print axioms EM.RB_T120_c63.zeta_ne_zero_rect
