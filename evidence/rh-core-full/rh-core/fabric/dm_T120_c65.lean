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

namespace RB_T120_c65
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

theorem logb48 : (483900126363367/125000000000000) ≤ Real.log (((48:ℕ)):ℝ) ∧ Real.log (((48:ℕ)):ℝ) ≤ (1935600505454401/500000000000000) :=
  log_next 47 (by norm_num) 40 (240634225106819/62500000000000) (3850147601710969/1000000000000000) (483900126363367/125000000000000) (1935600505454401/500000000000000) logb47.1 logb47.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb49 : (3891820298109671/1000000000000000) ≤ Real.log (((49:ℕ)):ℝ) ∧ Real.log (((49:ℕ)):ℝ) ≤ (1945910149055769/500000000000000) :=
  log_next 48 (by norm_num) 40 (483900126363367/125000000000000) (1935600505454401/500000000000000) (3891820298109671/1000000000000000) (1945910149055769/500000000000000) logb48.1 logb48.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb50 : (391202300542719/100000000000000) ≤ Real.log (((50:ℕ)):ℝ) ∧ Real.log (((50:ℕ)):ℝ) ≤ (1956011502714529/500000000000000) :=
  log_next 49 (by norm_num) 40 (3891820298109671/1000000000000000) (1945910149055769/500000000000000) (391202300542719/100000000000000) (1956011502714529/500000000000000) logb49.1 logb49.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb51 : (3931825632723369/1000000000000000) ≤ Real.log (((51:ℕ)):ℝ) ∧ Real.log (((51:ℕ)):ℝ) ≤ (1965912816362619/500000000000000) :=
  log_next 50 (by norm_num) 40 (391202300542719/100000000000000) (1956011502714529/500000000000000) (3931825632723369/1000000000000000) (1965912816362619/500000000000000) logb50.1 logb50.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((437930619/625000000) ≤ Real.cos (1627/2048) ∧ Real.cos (1627/2048) ≤ (1401377981/2000000000)) ∧ ((7134668447/10000000000) ≤ Real.sin (1627/2048) ∧ Real.sin (1627/2048) ≤ (222958389/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((24520389/80000000) ≤ Real.cos (2579/2048) ∧ Real.cos (2579/2048) ≤ (1532524313/5000000000)) ∧ ((380747637/400000000) ≤ Real.sin (2579/2048) ∧ Real.sin (2579/2048) ≤ (4759345463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-45174693/2500000000) ≤ Real.cos (1627/1024) ∧ Real.cos (1627/1024) ≤ (-180698771/10000000000)) ∧ ((312448977/312500000) ≤ Real.sin (1627/1024) ∧ Real.sin (1627/1024) ≤ (1999673453/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2321812277/5000000000) ≤ Real.cos (2103/1024) ∧ Real.cos (2103/1024) ≤ (-4643624553/10000000000)) ∧ ((4428226253/5000000000) ≤ Real.sin (2103/1024) ∧ Real.sin (2103/1024) ≤ (8856452507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1224944253/2000000000) ≤ Real.cos (4567/2048) ∧ Real.cos (4567/2048) ≤ (-382795079/625000000)) ∧ ((988115231/1250000000) ≤ Real.sin (4567/2048) ∧ Real.sin (4567/2048) ≤ (7904921849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3630058593/5000000000) ≤ Real.cos (4881/2048) ∧ Real.cos (4881/2048) ≤ (-1452023437/2000000000)) ∧ ((3438411641/5000000000) ≤ Real.sin (4881/2048) ∧ Real.sin (4881/2048) ≤ (6876823283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1014780659/1250000000) ≤ Real.cos (5157/2048) ∧ Real.cos (5157/2048) ≤ (-8118245271/10000000000)) ∧ ((5839014789/10000000000) ≤ Real.sin (5157/2048) ∧ Real.sin (5157/2048) ≤ (583901479/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4382068827/5000000000) ≤ Real.cos (5405/2048) ∧ Real.cos (5405/2048) ≤ (-8764137653/10000000000)) ∧ ((4815588353/10000000000) ≤ Real.sin (5405/2048) ∧ Real.sin (5405/2048) ≤ (2407794177/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4617775923/5000000000) ≤ Real.cos (1407/512) ∧ Real.cos (1407/512) ≤ (-1847110369/2000000000)) ∧ ((383465541/1000000000) ≤ Real.sin (1407/512) ∧ Real.sin (1407/512) ≤ (3834655411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9572521827/10000000000) ≤ Real.cos (5833/2048) ∧ Real.cos (5833/2048) ≤ (-4786260913/5000000000)) ∧ ((2892546607/10000000000) ≤ Real.sin (5833/2048) ∧ Real.sin (5833/2048) ≤ (180784163/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9796392763/10000000000) ≤ Real.cos (1505/512) ∧ Real.cos (1505/512) ≤ (-4898196381/5000000000)) ∧ ((2007657549/10000000000) ≤ Real.sin (1505/512) ∧ Real.sin (1505/512) ≤ (40153151/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-993142441/1000000000) ≤ Real.cos (3097/1024) ∧ Real.cos (3097/1024) ≤ (-9931424409/10000000000)) ∧ ((1169106153/10000000000) ≤ Real.sin (3097/1024) ∧ Real.sin (3097/1024) ≤ (584553077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1249093947/1250000000) ≤ Real.cos (1589/512) ∧ Real.cos (1589/512) ≤ (-399710063/400000000)) ∧ ((380678281/10000000000) ≤ Real.sin (1589/512) ∧ Real.sin (1589/512) ≤ (190339141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9993469591/10000000000) ≤ Real.cos (1627/512) ∧ Real.cos (1627/512) ≤ (-999346959/1000000000)) ∧ ((-180669269/5000000000) ≤ Real.sin (1627/512) ∧ Real.sin (1627/512) ≤ (-361338537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9944423873/10000000000) ≤ Real.cos (3325/1024) ∧ Real.cos (3325/1024) ≤ (-155381623/156250000)) ∧ ((-1052821851/10000000000) ≤ Real.sin (3325/1024) ∧ Real.sin (3325/1024) ≤ (-21056437/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9854308543/10000000000) ≤ Real.cos (53/16) ∧ Real.cos (53/16) ≤ (-4927154271/5000000000)) ∧ ((-850382731/5000000000) ≤ Real.sin (53/16) ∧ Real.sin (53/16) ≤ (-1700765461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1945993533/2000000000) ≤ Real.cos (6911/2048) ∧ Real.cos (6911/2048) ≤ (-608122979/625000000)) ∧ ((-2308187439/10000000000) ≤ Real.sin (6911/2048) ∧ Real.sin (6911/2048) ≤ (-1154093719/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4788348697/5000000000) ≤ Real.cos (879/256) ∧ Real.cos (879/256) ≤ (-9576697393/10000000000)) ∧ ((-2878691897/10000000000) ≤ Real.sin (879/256) ∧ Real.sin (879/256) ≤ (-359836487/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-2350426909/2500000000) ≤ Real.cos (3573/1024) ∧ Real.cos (3573/1024) ≤ (-1880341527/2000000000)) ∧ ((-212939743/625000000) ≤ Real.sin (3573/1024) ∧ Real.sin (3573/1024) ≤ (-3407035887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2301787249/2500000000) ≤ Real.cos (7255/2048) ∧ Real.cos (7255/2048) ≤ (-1841429799/2000000000)) ∧ ((-3902359207/10000000000) ≤ Real.sin (7255/2048) ∧ Real.sin (7255/2048) ≤ (-1951179603/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2248766591/2500000000) ≤ Real.cos (115/32) ∧ Real.cos (115/32) ≤ (-8995066363/10000000000)) ∧ ((-546133871/1250000000) ≤ Real.sin (115/32) ∧ Real.sin (115/32) ≤ (-4369070967/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-8538950997/10000000000) ≤ Real.cos (7555/2048) ∧ Real.cos (7555/2048) ≤ (-2134737749/2500000000)) ∧ ((-2602225773/5000000000) ≤ Real.sin (7555/2048) ∧ Real.sin (7555/2048) ≤ (-1040890309/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-8296621653/10000000000) ≤ Real.cos (7647/2048) ∧ Real.cos (7647/2048) ≤ (-2074155413/2500000000)) ∧ ((-2791328947/5000000000) ≤ Real.sin (7647/2048) ∧ Real.sin (7647/2048) ≤ (-5582657893/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-50289121/62500000) ≤ Real.cos (967/256) ∧ Real.cos (967/256) ≤ (-8046259359/10000000000)) ∧ ((-1187564067/2000000000) ≤ Real.sin (967/256) ∧ Real.sin (967/256) ≤ (-2968910167/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-7792958223/10000000000) ≤ Real.cos (7821/2048) ∧ Real.cos (7821/2048) ≤ (-3896479111/5000000000)) ∧ ((-6266562227/10000000000) ≤ Real.sin (7821/2048) ∧ Real.sin (7821/2048) ≤ (-3133281113/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-7532661661/10000000000) ≤ Real.cos (247/64) ∧ Real.cos (247/64) ≤ (-376633083/500000000)) ∧ ((-6577158073/10000000000) ≤ Real.sin (247/64) ∧ Real.sin (247/64) ≤ (-822144759/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-7273412347/10000000000) ≤ Real.cos (7983/2048) ∧ Real.cos (7983/2048) ≤ (-3636706173/5000000000)) ∧ ((-428922491/625000000) ≤ Real.sin (7983/2048) ∧ Real.sin (7983/2048) ≤ (-1372551971/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-7010309263/10000000000) ≤ Real.cos (2015/512) ∧ Real.cos (2015/512) ≤ (-3505154631/5000000000)) ∧ ((-7131308719/10000000000) ≤ Real.sin (2015/512) ∧ Real.sin (2015/512) ≤ (-3565654359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-3372255527/5000000000) ≤ Real.cos (8135/2048) ∧ Real.cos (8135/2048) ≤ (-6744511053/10000000000)) ∧ ((-7383195153/10000000000) ≤ Real.sin (8135/2048) ∧ Real.sin (8135/2048) ≤ (-461449697/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-3240415757/5000000000) ≤ Real.cos (8207/2048) ∧ Real.cos (8207/2048) ≤ (-6480831513/10000000000)) ∧ ((-304627833/400000000) ≤ Real.sin (8207/2048) ∧ Real.sin (8207/2048) ≤ (-475980989/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-6216794841/10000000000) ≤ Real.cos (8277/2048) ∧ Real.cos (8277/2048) ≤ (-155419871/250000000)) ∧ ((-1958179351/2500000000) ≤ Real.sin (8277/2048) ∧ Real.sin (8277/2048) ≤ (-7832717403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-2976672699/5000000000) ≤ Real.cos (8345/2048) ∧ Real.cos (8345/2048) ≤ (-5953345397/10000000000)) ∧ ((-8034779311/10000000000) ≤ Real.sin (8345/2048) ∧ Real.sin (8345/2048) ≤ (-803477931/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-2845682869/5000000000) ≤ Real.cos (8411/2048) ∧ Real.cos (8411/2048) ≤ (-5691365737/10000000000)) ∧ ((-4111215029/5000000000) ≤ Real.sin (8411/2048) ∧ Real.sin (8411/2048) ≤ (-8222430057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-2713788741/5000000000) ≤ Real.cos (2119/512) ∧ Real.cos (2119/512) ≤ (-5427577481/10000000000)) ∧ ((-524930809/625000000) ≤ Real.sin (2119/512) ∧ Real.sin (2119/512) ≤ (-8398892943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (129/256) 129 256 (679881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (172385/1048576) :=
  rpow_hi 37 (by norm_num) (1/2) 128 256 (172385/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-1292716503/2500000000) ≤ Real.cos (4269/1024) ∧ Real.cos (4269/1024) ≤ (-5170866011/10000000000)) ∧ ((-1069916357/1250000000) ≤ Real.sin (4269/1024) ∧ Real.sin (4269/1024) ≤ (-1711866171/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (129/256) 129 256 (1341611/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1360813/8388608) :=
  rpow_hi 38 (by norm_num) (1/2) 128 256 (1360813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-4913669187/10000000000) ≤ Real.cos (8599/2048) ∧ Real.cos (8599/2048) ≤ (-2456834593/5000000000)) ∧ ((-272172709/312500000) ≤ Real.sin (8599/2048) ∧ Real.sin (8599/2048) ≤ (-8709526687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (129/256) 129 256 (1324165/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2686507/16777216) :=
  rpow_hi 39 (by norm_num) (1/2) 128 256 (2686507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-931287041/2000000000) ≤ Real.cos (8659/2048) ∧ Real.cos (8659/2048) ≤ (-1164108801/2500000000)) ∧ ((-553107737/625000000) ≤ Real.sin (8659/2048) ∧ Real.sin (8659/2048) ≤ (-8849723791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (129/256) 129 256 (1307379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2652713/16777216) :=
  rpow_hi 40 (by norm_num) (1/2) 128 256 (2652713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-4408357841/10000000000) ≤ Real.cos (2179/512) ∧ Real.cos (2179/512) ≤ (-55104473/125000000)) ∧ ((-8975877737/10000000000) ≤ Real.sin (2179/512) ∧ Real.sin (2179/512) ≤ (-1121984717/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (129/256) 129 256 (322803/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2620163/16777216) :=
  rpow_hi 41 (by norm_num) (1/2) 128 256 (2620163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-4156865887/10000000000) ≤ Real.cos (8773/2048) ∧ Real.cos (8773/2048) ≤ (-2078432943/5000000000)) ∧ ((-9095079219/10000000000) ≤ Real.sin (8773/2048) ∧ Real.sin (8773/2048) ≤ (-4547539609/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (129/256) 129 256 (318907/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2588783/16777216) :=
  rpow_hi 42 (by norm_num) (1/2) 128 256 (2588783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-3911143721/10000000000) ≤ Real.cos (2207/512) ∧ Real.cos (2207/512) ≤ (-97778593/250000000)) ∧ ((-9203420821/10000000000) ≤ Real.sin (2207/512) ∧ Real.sin (2207/512) ≤ (-460171041/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 43 (by norm_num) (129/256) 129 256 (78787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((43:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (319813/2097152) :=
  rpow_hi 43 (by norm_num) (1/2) 128 256 (319813/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-146685761/400000000) ≤ Real.cos (4441/1024) ∧ Real.cos (4441/1024) ≤ (-458393003/1250000000)) ∧ ((-9303335677/10000000000) ≤ Real.sin (4441/1024) ∧ Real.sin (4441/1024) ≤ (-2325833919/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 44 (by norm_num) (129/256) 129 256 (2492145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((44:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2529263/16777216) :=
  rpow_hi 44 (by norm_num) (1/2) 128 256 (2529263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-3425182839/10000000000) ≤ Real.cos (8935/2048) ∧ Real.cos (8935/2048) ≤ (-1712591419/5000000000)) ∧ ((-939511163/1000000000) ≤ Real.sin (8935/2048) ∧ Real.sin (8935/2048) ≤ (-9395111629/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 45 (by norm_num) (129/256) 129 256 (2464083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((45:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1250501/8388608) :=
  rpow_hi 45 (by norm_num) (1/2) 128 256 (1250501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-796389173/2500000000) ≤ Real.cos (8987/2048) ∧ Real.cos (8987/2048) ≤ (-3185556691/10000000000)) ∧ ((-9479041543/10000000000) ≤ Real.sin (8987/2048) ∧ Real.sin (8987/2048) ≤ (-4739520771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 46 (by norm_num) (129/256) 129 256 (2436943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((46:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (618417/4194304) :=
  rpow_hi 46 (by norm_num) (1/2) 128 256 (618417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-1476604223/5000000000) ≤ Real.cos (9037/2048) ∧ Real.cos (9037/2048) ≤ (-590641689/2000000000)) ∧ ((-9553981363/10000000000) ≤ Real.sin (9037/2048) ∧ Real.sin (9037/2048) ≤ (-4776990681/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 47 (by norm_num) (129/256) 129 256 (602669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((47:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2447211/16777216) :=
  rpow_hi 47 (by norm_num) (1/2) 128 256 (2447211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-544759711/2000000000) ≤ Real.cos (4543/1024) ∧ Real.cos (4543/1024) ≤ (-1361899277/5000000000)) ∧ ((-9621898017/10000000000) ≤ Real.sin (4543/1024) ∧ Real.sin (4543/1024) ≤ (-300684313/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 48 (by norm_num) (129/256) 129 256 (2385237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((48:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2421585/16777216) :=
  rpow_hi 48 (by norm_num) (1/2) 128 256 (2421585/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-1246414759/5000000000) ≤ Real.cos (9135/2048) ∧ Real.cos (9135/2048) ≤ (-2492829517/10000000000)) ∧ ((-1936861389/2000000000) ≤ Real.sin (9135/2048) ∧ Real.sin (9135/2048) ≤ (-9457331/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 49 (by norm_num) (129/256) 129 256 (1180291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((49:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (599187/4194304) :=
  rpow_hi 49 (by norm_num) (1/2) 128 256 (599187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-2269945331/10000000000) ≤ Real.cos (4591/1024) ∧ Real.cos (4591/1024) ≤ (-226994533/1000000000)) ∧ ((-389558413/400000000) ≤ Real.sin (4591/1024) ∧ Real.sin (4591/1024) ≤ (-2434740081/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 50 (by norm_num) (129/256) 129 256 (73021/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((50:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2372659/16777216) :=
  rpow_hi 50 (by norm_num) (1/2) 128 256 (2372659/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-511466423/2500000000) ≤ Real.cos (9229/2048) ∧ Real.cos (9229/2048) ≤ (-2045865691/10000000000)) ∧ ((-1223560593/1250000000) ≤ Real.sin (9229/2048) ∧ Real.sin (9229/2048) ≤ (-9788484743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 51 (by norm_num) (129/256) 129 256 (2313471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((51:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2349283/16777216) :=
  rpow_hi 51 (by norm_num) (1/2) 128 256 (2349283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 130 256 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((29:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3074743/16777216) :=
  rpow_hi 29 (by norm_num) (129/256) 129 256 (3074743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (65/128) 130 256 (745691/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((30:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1511331/8388608) :=
  rpow_hi 30 (by norm_num) (129/256) 129 256 (1511331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (65/128) 130 256 (2933509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((31:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2973129/16777216) :=
  rpow_hi 31 (by norm_num) (129/256) 129 256 (2973129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (65/128) 130 256 (2886593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((32:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1462971/8388608) :=
  rpow_hi 32 (by norm_num) (129/256) 129 256 (1462971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (65/128) 130 256 (2841837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((33:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2880923/16777216) :=
  rpow_hi 33 (by norm_num) (129/256) 129 256 (2880923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (65/128) 130 256 (349885/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((34:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2837909/16777216) :=
  rpow_hi 34 (by norm_num) (129/256) 129 256 (2837909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (65/128) 130 256 (2758179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((35:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2796757/16777216) :=
  rpow_hi 35 (by norm_num) (129/256) 129 256 (2796757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (65/128) 130 256 (2719003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((36:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (344667/2097152) :=
  rpow_hi 36 (by norm_num) (129/256) 129 256 (344667/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (65/128) 130 256 (1340717/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((37:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2719529/16777216) :=
  rpow_hi 37 (by norm_num) (129/256) 129 256 (2719529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (65/128) 130 256 (2645365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((38:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2683227/16777216) :=
  rpow_hi 38 (by norm_num) (129/256) 129 256 (2683227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (65/128) 130 256 (652675/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((39:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2648335/16777216) :=
  rpow_hi 39 (by norm_num) (129/256) 129 256 (2648335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 40 (by norm_num) (65/128) 130 256 (1288675/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((40:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2614763/16777216) :=
  rpow_hi 40 (by norm_num) (129/256) 129 256 (2614763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 41 (by norm_num) (65/128) 130 256 (1272617/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((41:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2582429/16777216) :=
  rpow_hi 41 (by norm_num) (129/256) 129 256 (2582429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 42 (by norm_num) (65/128) 130 256 (2514277/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((42:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2551261/16777216) :=
  rpow_hi 42 (by norm_num) (129/256) 129 256 (2551261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt232 : ((6982462949/10000000000) ≤ Real.cos (817/1024) ∧ Real.cos (817/1024) ≤ (139649259/200000000)) ∧ ((894822007/1250000000) ≤ Real.sin (817/1024) ∧ Real.sin (817/1024) ≤ (7158576057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((188658393/625000000) ≤ Real.cos (2589/2048) ∧ Real.cos (2589/2048) ≤ (3018534289/10000000000)) ∧ ((9533543451/10000000000) ≤ Real.sin (2589/2048) ∧ Real.sin (2589/2048) ≤ (2383385863/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-30520113/1250000000) ≤ Real.cos (3267/2048) ∧ Real.cos (3267/2048) ≤ (-244160903/10000000000)) ∧ ((2499254707/2500000000) ≤ Real.sin (3267/2048) ∧ Real.sin (3267/2048) ≤ (9997018829/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-2775610311/10000000000) ≤ Real.cos (3793/2048) ∧ Real.cos (3793/2048) ≤ (-277561031/1000000000)) ∧ ((4803540033/5000000000) ≤ Real.sin (3793/2048) ∧ Real.sin (3793/2048) ≤ (9607080067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-3098896659/5000000000) ≤ Real.cos (2293/1024) ∧ Real.cos (2293/1024) ≤ (-6197793317/10000000000)) ∧ ((980970167/1250000000) ≤ Real.sin (2293/1024) ∧ Real.sin (2293/1024) ≤ (7847761337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-7326926409/10000000000) ≤ Real.cos (4901/2048) ∧ Real.cos (4901/2048) ≤ (-915865801/1250000000)) ∧ ((6805596917/10000000000) ≤ Real.sin (4901/2048) ∧ Real.sin (4901/2048) ≤ (3402798459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-163553803/200000000) ≤ Real.cos (2589/1024) ∧ Real.cos (2589/1024) ≤ (-8177690149/10000000000)) ∧ ((143886639/250000000) ≤ Real.sin (2589/1024) ∧ Real.sin (2589/1024) ≤ (5755465561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-176307219/200000000) ≤ Real.cos (5427/2048) ∧ Real.cos (5427/2048) ≤ (-8815360949/10000000000)) ∧ ((472116631/1000000000) ≤ Real.sin (5427/2048) ∧ Real.sin (5427/2048) ≤ (4721166311/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-1855606703/2000000000) ≤ Real.cos (5651/2048) ∧ Real.cos (5651/2048) ≤ (-4639016757/5000000000)) ∧ ((932674049/2500000000) ≤ Real.sin (5651/2048) ∧ Real.sin (5651/2048) ≤ (3730696197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-1920880429/2000000000) ≤ Real.cos (183/64) ∧ Real.cos (183/64) ≤ (-300137567/312500000)) ∧ ((2784862553/10000000000) ≤ Real.sin (183/64) ∧ Real.sin (183/64) ≤ (1392431277/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-4910084907/5000000000) ≤ Real.cos (6045/2048) ∧ Real.cos (6045/2048) ≤ (-9820169813/10000000000)) ∧ ((943963033/5000000000) ≤ Real.sin (6045/2048) ∧ Real.sin (6045/2048) ≤ (1887926067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-9945465861/10000000000) ≤ Real.cos (1555/512) ∧ Real.cos (1555/512) ≤ (-497273293/500000000)) ∧ ((130366599/1250000000) ≤ Real.sin (1555/512) ∧ Real.sin (1555/512) ≤ (1042932793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-1249597377/1250000000) ≤ Real.cos (3191/1024) ∧ Real.cos (3191/1024) ≤ (-1999355803/2000000000)) ∧ ((63447477/2500000000) ≤ Real.sin (3191/1024) ∧ Real.sin (3191/1024) ≤ (253789909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-9988077091/10000000000) ≤ Real.cos (3267/1024) ∧ Real.cos (3267/1024) ≤ (-998807709/1000000000)) ∧ ((-488176231/10000000000) ≤ Real.sin (3267/1024) ∧ Real.sin (3267/1024) ≤ (-48817623/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-4964840053/5000000000) ≤ Real.cos (6677/2048) ∧ Real.cos (6677/2048) ≤ (-1985936021/2000000000)) ∧ ((-236765961/2000000000) ≤ Real.sin (6677/2048) ∧ Real.sin (6677/2048) ≤ (-295957451/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-2457533911/2500000000) ≤ Real.cos (1703/512) ∧ Real.cos (1703/512) ≤ (-9830135643/10000000000)) ∧ ((-458832297/2500000000) ≤ Real.sin (1703/512) ∧ Real.sin (1703/512) ≤ (-1835329187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-303046939/312500000) ≤ Real.cos (6939/2048) ∧ Real.cos (6939/2048) ≤ (-9697502047/10000000000)) ∧ ((-2440994477/10000000000) ≤ Real.sin (6939/2048) ∧ Real.sin (6939/2048) ≤ (-610248619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-9536446479/10000000000) ≤ Real.cos (1765/512) ∧ Real.cos (1765/512) ≤ (-4768223239/5000000000)) ∧ ((-3009350189/10000000000) ≤ Real.sin (1765/512) ∧ Real.sin (1765/512) ≤ (-752337547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-1870504507/2000000000) ≤ Real.cos (7175/2048) ∧ Real.cos (7175/2048) ≤ (-4676261267/5000000000)) ∧ ((-1769909761/5000000000) ≤ Real.sin (7175/2048) ∧ Real.sin (7175/2048) ≤ (-3539819521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-9148999773/10000000000) ≤ Real.cos (7285/2048) ∧ Real.cos (7285/2048) ≤ (-2287249943/2500000000)) ∧ ((-201840303/500000000) ≤ Real.sin (7285/2048) ∧ Real.sin (7285/2048) ≤ (-4036806059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-8930103541/10000000000) ≤ Real.cos (3695/1024) ∧ Real.cos (3695/1024) ≤ (-446505177/500000000)) ∧ ((-4500361181/10000000000) ≤ Real.sin (3695/1024) ∧ Real.sin (3695/1024) ≤ (-225018059/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-8699803253/10000000000) ≤ Real.cos (3745/1024) ∧ Real.cos (3745/1024) ≤ (-2174950813/2500000000)) ∧ ((-1232716091/2500000000) ≤ Real.sin (3745/1024) ∧ Real.sin (3745/1024) ≤ (-4930864363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-8459197481/10000000000) ≤ Real.cos (3793/1024) ∧ Real.cos (3793/1024) ≤ (-211479937/250000000)) ∧ ((-2666551049/5000000000) ≤ Real.sin (3793/1024) ∧ Real.sin (3793/1024) ≤ (-5333102097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-4104191711/5000000000) ≤ Real.cos (7679/2048) ∧ Real.cos (7679/2048) ≤ (-8208383421/10000000000)) ∧ ((-5711605869/10000000000) ≤ Real.sin (7679/2048) ∧ Real.sin (7679/2048) ≤ (-1427901467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-7952502503/10000000000) ≤ Real.cos (971/256) ∧ Real.cos (971/256) ≤ (-3976251251/5000000000)) ∧ ((-1212562641/2000000000) ≤ Real.sin (971/256) ∧ Real.sin (971/256) ≤ (-1515703301/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-7694095903/10000000000) ≤ Real.cos (7853/2048) ∧ Real.cos (7853/2048) ≤ (-3847047951/5000000000)) ∧ ((-6387557299/10000000000) ≤ Real.sin (7853/2048) ∧ Real.sin (7853/2048) ≤ (-3193778649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-1857244563/2500000000) ≤ Real.cos (31/8) ∧ Real.cos (31/8) ≤ (-7428978251/10000000000)) ∧ ((-6694048263/10000000000) ≤ Real.sin (31/8) ∧ Real.sin (31/8) ≤ (-3347024131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-3580945673/5000000000) ≤ Real.cos (501/128) ∧ Real.cos (501/128) ≤ (-1432378269/2000000000)) ∧ ((-6979062427/10000000000) ≤ Real.sin (501/128) ∧ Real.sin (501/128) ≤ (-3489531213/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-6894495401/10000000000) ≤ Real.cos (8093/2048) ∧ Real.cos (8093/2048) ≤ (-34472477/50000000)) ∧ ((-7243337157/10000000000) ≤ Real.sin (8093/2048) ∧ Real.sin (8093/2048) ≤ (-1810834289/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-1324934631/2000000000) ≤ Real.cos (1021/256) ∧ Real.cos (1021/256) ≤ (-3312336577/5000000000)) ∧ ((-1872727049/2500000000) ≤ Real.sin (1021/256) ∧ Real.sin (1021/256) ≤ (-1498181639/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-1270702359/2000000000) ≤ Real.cos (8241/2048) ∧ Real.cos (8241/2048) ≤ (-3176755897/5000000000)) ∧ ((-1930558337/2500000000) ≤ Real.sin (8241/2048) ∧ Real.sin (8241/2048) ≤ (-7722233347/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-243436351/400000000) ≤ Real.cos (8311/2048) ∧ Real.cos (8311/2048) ≤ (-3042954387/5000000000)) ∧ ((-7934841801/10000000000) ≤ Real.sin (8311/2048) ∧ Real.sin (8311/2048) ≤ (-39674209/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-5819141247/10000000000) ≤ Real.cos (8379/2048) ∧ Real.cos (8379/2048) ≤ (-2909570623/5000000000)) ∧ ((-1016562799/1250000000) ≤ Real.sin (8379/2048) ∧ Real.sin (8379/2048) ≤ (-8132502391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-1110004287/2000000000) ≤ Real.cos (4223/1024) ∧ Real.cos (4223/1024) ≤ (-2775010717/5000000000)) ∧ ((-8318489171/10000000000) ≤ Real.sin (4223/1024) ∧ Real.sin (4223/1024) ≤ (-831848917/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-2643700603/5000000000) ≤ Real.cos (4255/1024) ∧ Real.cos (4255/1024) ≤ (-1057480241/2000000000)) ∧ ((-8487837681/10000000000) ≤ Real.sin (4255/1024) ∧ Real.sin (4255/1024) ≤ (-106097971/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-1004768083/2000000000) ≤ Real.cos (8573/2048) ∧ Real.cos (8573/2048) ≤ (-2511920207/5000000000)) ∧ ((-4323222973/5000000000) ≤ Real.sin (8573/2048) ∧ Real.sin (8573/2048) ≤ (-1729289189/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-4764114449/10000000000) ≤ Real.cos (4317/1024) ∧ Real.cos (4317/1024) ≤ (-297757153/625000000)) ∧ ((-4396112303/5000000000) ≤ Real.sin (4317/1024) ∧ Real.sin (4317/1024) ≤ (-1758444921/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-4504522201/10000000000) ≤ Real.cos (4347/1024) ∧ Real.cos (4347/1024) ≤ (-22522611/50000000)) ∧ ((-8928005363/10000000000) ≤ Real.sin (4347/1024) ∧ Real.sin (4347/1024) ≤ (-4464002681/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((-4249905813/10000000000) ≤ Real.cos (547/128) ∧ Real.cos (547/128) ≤ (-1062476453/2500000000)) ∧ ((-9051977717/10000000000) ≤ Real.sin (547/128) ∧ Real.sin (547/128) ≤ (-2262994429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-1998178741/5000000000) ≤ Real.cos (8809/2048) ∧ Real.cos (8809/2048) ≤ (-3996357481/10000000000)) ∧ ((-4583370127/5000000000) ≤ Real.sin (8809/2048) ∧ Real.sin (8809/2048) ≤ (-9166740253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-3748768933/10000000000) ≤ Real.cos (277/64) ∧ Real.cos (277/64) ≤ (-937192233/2500000000)) ∧ ((-4635373003/5000000000) ≤ Real.sin (277/64) ∧ Real.sin (277/64) ≤ (-1854149201/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-1749238437/5000000000) ≤ Real.cos (8919/2048) ∧ Real.cos (8919/2048) ≤ (-3498476873/10000000000)) ∧ ((-4684032973/5000000000) ≤ Real.sin (8919/2048) ∧ Real.sin (8919/2048) ≤ (-1873613189/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-3254897203/10000000000) ≤ Real.cos (2243/512) ∧ Real.cos (2243/512) ≤ (-1627448601/5000000000)) ∧ ((-9455455791/10000000000) ≤ Real.sin (2243/512) ∧ Real.sin (2243/512) ≤ (-945545579/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-603689871/2000000000) ≤ Real.cos (9023/2048) ∧ Real.cos (9023/2048) ≤ (-1509224677/5000000000)) ∧ ((-1191696293/1250000000) ≤ Real.sin (9023/2048) ∧ Real.sin (9023/2048) ≤ (-9533570343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-347516223/1250000000) ≤ Real.cos (4537/1024) ∧ Real.cos (4537/1024) ≤ (-2780129783/10000000000)) ∧ ((-9605773181/10000000000) ≤ Real.sin (4537/1024) ∧ Real.sin (4537/1024) ≤ (-480288659/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-2544808631/10000000000) ≤ Real.cos (2281/512) ∧ Real.cos (2281/512) ≤ (-254480863/1000000000)) ∧ ((-9670778099/10000000000) ≤ Real.sin (2281/512) ∧ Real.sin (2281/512) ≤ (-4835389049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-5793679/25000000) ≤ Real.cos (2293/512) ∧ Real.cos (2293/512) ≤ (-2317471599/10000000000)) ∧ ((-4863880277/5000000000) ≤ Real.sin (2293/512) ∧ Real.sin (2293/512) ≤ (-9727760553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-2088861601/10000000000) ≤ Real.cos (2305/512) ∧ Real.cos (2305/512) ≤ (-2611077/12500000)) ∧ ((-1955879927/2000000000) ≤ Real.sin (2305/512) ∧ Real.sin (2305/512) ≤ (-4889699817/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-465975419/2500000000) ≤ Real.cos (9267/2048) ∧ Real.cos (9267/2048) ≤ (-74556067/400000000)) ∧ ((-245618951/250000000) ≤ Real.sin (9267/2048) ∧ Real.sin (9267/2048) ≤ (-9824758039/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp282 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (131/256) 131 256 (2943397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (((30:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2982769/16777216) :=
  rpow_hi 30 (by norm_num) (65/128) 130 256 (2982769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (131/256) 131 256 (1447211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (((31:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1466757/8388608) :=
  rpow_hi 31 (by norm_num) (65/128) 130 256 (1466757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (131/256) 131 256 (2847777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (((32:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1443299/8388608) :=
  rpow_hi 32 (by norm_num) (65/128) 130 256 (1443299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (131/256) 131 256 (1401643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (((33:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1420921/8388608) :=
  rpow_hi 33 (by norm_num) (65/128) 130 256 (1420921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp388 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp389 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp390 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp391 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp392 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp393 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp394 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp395 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp396 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp397 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp398 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (131/256) 131 256 (690197/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp399 : (((34:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2799085/16777216) :=
  rpow_hi 34 (by norm_num) (65/128) 130 256 (2799085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp400 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (131/256) 131 256 (1360069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp401 : (((35:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (344773/2097152) :=
  rpow_hi 35 (by norm_num) (65/128) 130 256 (344773/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp402 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp403 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨51, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4932928007/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (992585917/2000000000) := imul_nn (4932928007/10000000000) (992585917/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (5023185039/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5053133869/10000000000) := imul_nn (5023185039/10000000000) (5053133869/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14932928007/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2992585917/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5023185039/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5053133869/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (436757153/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1784664651/10000000000) := imul_nn (436757153/2500000000) (1784664651/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (341702199/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5500468931/10000000000) := imul_nn (341702199/625000000) (5500468931/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16679956619/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4186898559/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10490420223/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (26384007/25000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-106811911/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-73487343/10000000000) := imul_px (-106811911/10000000000) (-73487343/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1242965171/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4999482349/10000000000) := imul_nn (1242965171/2500000000) (4999482349/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4143286177/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16674106893/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15462280907/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15553085149/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-306679759/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1185375399/10000000000) := imul_px (-306679759/2500000000) (-1185375399/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (854729751/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1077537887/2500000000) := imul_nn (854729751/2000000000) (1077537887/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1918303209/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7744365747/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9867964831/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19863236697/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-382322767/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-466689997/2500000000) := imul_px (-382322767/2000000000) (-466689997/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (447764937/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (226496829/625000000) := imul_nn (447764937/1250000000) (226496829/625000000) hp6 hs6 (by norm_num)
  have hS6 : (13434811837/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6810985753/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11659024579/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23487185961/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-582299391/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-91328351/400000000) := imul_px (-582299391/2500000000) (-91328351/400000000) hp7 hc7 (by norm_num)
  have hi7 : (2954147563/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (187427303/625000000) := imul_nn (2954147563/10000000000) (187427303/625000000) hp7 hs7 (by norm_num)
  have hS7 : (11105614273/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11338762731/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26272196721/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26486022809/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-80589091/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2534127899/10000000000) := imul_px (-80589091/312500000) (-2534127899/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2399047/10000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2444005447/10000000000) := imul_nn (2399047/10000000) (2444005447/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8526763361/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (550289677/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28671243721/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (904063383/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2716416367/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2672671011/10000000000) := imul_px (-2716416367/10000000000) (-2672671011/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1915432311/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1960706071/10000000000) := imul_nn (1915432311/10000000000) (1960706071/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2905173497/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6131963821/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (477916813/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30890734327/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-173747549/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2738184037/10000000000) := imul_px (-173747549/625000000) (-2738184037/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1493839577/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (384571361/2500000000) := imul_nn (1493839577/10000000000) (384571361/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (303038621/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (424222473/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32080515609/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32429019771/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-697828887/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2751986733/10000000000) := imul_px (-697828887/2500000000) (-2751986733/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (282357281/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (117230691/1000000000) := imul_nn (282357281/2500000000) (117230691/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (119535331/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (641793051/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33209944733/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33601326681/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1384194119/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-546323151/2000000000) := imul_px (-1384194119/5000000000) (-546323151/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (810414797/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (851677923/10000000000) := imul_nn (810414797/10000000000) (851677923/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-316164697/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-130613919/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3402035953/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8613251151/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-42507839/156250000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2686454633/10000000000) := imul_px (-42507839/156250000) (-2686454633/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (106899997/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (573754981/10000000000) := imul_nn (106899997/2000000000) (573754981/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-656227409/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4776277337/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6910971903/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7005351917/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3164639/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3178017/1048576) := imul_nn (3164639/1048576) (3178017/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3097/1024) (6689/1048576) (by norm_num) hx14
  have hc14 : (-621180143/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9923764459/10000000000) := cos_encl2 _ (3097/1024) (isub (-621180143/625000000) (-9923764459/10000000000) (imul_py (-993142441/1000000000) (-9931222337/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-3728939/5000000000) (3728939/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (552864271/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232459977/10000000000) := sin_encl2 _ (3097/1024) (iadd (552864271/5000000000) (1232459977/10000000000) (imul_nn (233816473/2000000000) (584553077/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63353823/10000000000) (63353823/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-531255891/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2625035253/10000000000) := imul_px (-531255891/2000000000) (-2625035253/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (146243717/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (164694481/5000000000) := imul_nn (146243717/5000000000) (164694481/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7906098727/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-740131259/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34847346949/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35356148547/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (811861/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (815275/262144) := imul_nn (811861/262144) (815275/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1589/512) (1707/262144) (by norm_num) hx15
  have hc15 : (-1999046087/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9990060859/10000000000) := cos_encl2 _ (1589/512) (isub (-1999046087/2000000000) (-9990060859/10000000000) (imul_py (-1249093947/1250000000) (-4996269859/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2478859/10000000000) (2478859/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (315600527/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (89149593/2000000000) := sin_encl2 _ (1589/512) (iadd (315600527/10000000000) (89149593/2000000000) (imul_nn (38067021/1000000000) (190339141/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-65069683/10000000000) (65069683/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-516151773/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2552279121/10000000000) := imul_px (-516151773/2000000000) (-2552279121/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (80630203/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (23018339/2000000000) := imul_nn (80630203/10000000000) (23018339/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1310857199/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9953591711/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (545749643/156250000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17735620121/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1662595/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1669501/524288) := imul_nn (1662595/524288) (1669501/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1627/512) (3453/524288) (by norm_num) hx16
  have hc16 : (-4997924697/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4995436523/5000000000) := cos_encl2 _ (1627/512) (isub (-4997924697/5000000000) (-4995436523/5000000000) (imul_py (-9993469591/10000000000) (-9993252849/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-2379803/10000000000) (2379803/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-427156277/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-295512961/10000000000) := sin_encl2 _ (1627/512) (iadd (-427156277/10000000000) (-295512961/10000000000) (imul_py (-180669269/5000000000) (-3613307/100000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65817739/10000000000) (65817739/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2498963541/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1235405837/5000000000) := imul_px (-2498963541/10000000000) (-1235405837/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-106789121/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-73082389/10000000000) := imul_px (-106789121/10000000000) (-73082389/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12985821133/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2484880677/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (34821188031/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (35398157853/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (212361/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (213239/65536) := imul_nn (212361/65536) (213239/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3325/1024) (439/65536) (by norm_num) hx17
  have hc17 : (-1990295263/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-62107177/62500000) := cos_encl2 _ (3325/1024) (isub (-1990295263/2000000000) (-62107177/62500000) (imul_py (-9944423873/10000000000) (-4972100381/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3526221/5000000000) (3526221/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1119435653/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-986184427/10000000000) := sin_encl2 _ (3325/1024) (iadd (-1119435653/10000000000) (-986184427/10000000000) (imul_py (-1052821851/10000000000) (-1052798229/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33306901/5000000000) (33306901/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2413588971/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2383584793/10000000000) := imul_px (-2413588971/10000000000) (-2383584793/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-67875797/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-23655219/1000000000) := imul_px (-67875797/2500000000) (-23655219/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (-1924926263/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7403994089/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (34549684843/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (35161605663/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (216635/65536) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (217541/65536) := imul_nn (216635/65536) (217541/65536) hT hL18 (by norm_num)
  have hd18 := dtrig _ (53/16) (453/65536) (by norm_num) hx18
  have hc18 : (-2466516157/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4921158521/5000000000) := cos_encl2 _ (53/16) (isub (-2466516157/2500000000) (-4921158521/5000000000) (imul_py (-9854308543/10000000000) (-9854073127/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2351217/2000000000) (2351217/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-442220181/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-51019049/312500000) := sin_encl2 _ (53/16) (iadd (-442220181/2500000000) (-51019049/312500000) (imul_py (-850382731/5000000000) (-170072483/1000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34057631/5000000000) (34057631/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2325455067/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1146904977/5000000000) := imul_px (-2325455067/10000000000) (-1146904977/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-26058089/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-15219571/400000000) := imul_px (-26058089/625000000) (-15219571/400000000) hp18 hs18 (by norm_num)
  have hS18 : (-17724865171/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-4275449533/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (34132755419/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (8695279097/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3531099/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3545765/1048576) := imul_nn (3531099/1048576) (3545765/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6911/2048) (7333/1048576) (by norm_num) hx19
  have hc19 : (-4873054749/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9713587903/10000000000) := cos_encl2 _ (6911/2048) (isub (-4873054749/5000000000) (-9713587903/10000000000) (imul_py (-1945993533/2000000000) (-1216216217/1250000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-16141833/10000000000) (16141833/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1188115981/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-280010809/1250000000) := sin_encl2 _ (6911/2048) (iadd (-1188115981/5000000000) (-280010809/1250000000) (imul_py (-2308187439/10000000000) (-461626199/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68044523/10000000000) (68044523/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-111795621/500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2202964391/10000000000) := imul_px (-111795621/500000000) (-2202964391/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-545145379/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-20321351/400000000) := imul_px (-545145379/10000000000) (-20321351/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-19960777591/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19304762523/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (839690251/250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (34273082613/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (449101/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (450995/131072) := imul_nn (449101/131072) (450995/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (879/256) (947/131072) (by norm_num) hx20
  have hc20 : (-9597496049/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-477782439/500000000) := cos_encl2 _ (879/256) (isub (-9597496049/10000000000) (-477782439/500000000) (imul_py (-4788348697/5000000000) (-1915289487/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-4159731/2000000000) (4159731/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2947883887/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-280942477/1000000000) := sin_encl2 _ (879/256) (iadd (-2947883887/10000000000) (-280942477/1000000000) (imul_py (-2878691897/10000000000) (-71965419/250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-6919199/1000000000) (6919199/1000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2146066763/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-527962163/2500000000) := imul_px (-2146066763/10000000000) (-527962163/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-164791827/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-310448827/5000000000) := imul_px (-164791827/2500000000) (-310448827/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-11053422177/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-856664447/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (8232110683/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (33652184959/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3651217/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3666287/1048576) := imul_nn (3651217/1048576) (3666287/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3573/1024) (7535/1048576) (by norm_num) hx21
  have hc21 : (-4713095189/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9376982151/10000000000) := cos_encl2 _ (3573/1024) (isub (-4713095189/5000000000) (-9376982151/10000000000) (imul_py (-2350426909/2500000000) (-9401464893/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-12241371/5000000000) (12241371/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1737297979/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-3339387851/10000000000) := sin_encl2 _ (3573/1024) (iadd (-1737297979/5000000000) (-3339387851/10000000000) (imul_py (-212939743/625000000) (-3406947921/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6756007/1000000000) (6756007/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2056964681/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-505508237/2500000000) := imul_px (-2056964681/10000000000) (-505508237/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-18955487/250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-720098657/10000000000) := imul_px (-18955487/250000000) (-720098657/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-4832761807/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23438644123/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (8042555813/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (16466043151/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (926703/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (930577/262144) := imul_nn (926703/262144) (930577/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7255/2048) (1937/262144) (by norm_num) hx22
  have hc22 : (-2308995949/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9178062847/10000000000) := cos_encl2 _ (7255/2048) (isub (-2308995949/2500000000) (-9178062847/10000000000) (imul_py (-2301787249/2500000000) (-9206897647/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-72087/25000000) (72087/25000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3970391463/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1917110209/5000000000) := sin_encl2 _ (7255/2048) (iadd (-3970391463/10000000000) (-1917110209/5000000000) (imul_py (-3902359207/10000000000) (-1951126337/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-265751/39062500) (265751/39062500) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-393823951/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1933283691/10000000000) := imul_px (-393823951/2000000000) (-1933283691/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-846490903/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-161529419/2000000000) := imul_px (-846490903/10000000000) (-161529419/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2613292879/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12685963907/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (31323732349/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (32124439207/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3760425/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3776215/1048576) := imul_nn (3760425/1048576) (3776215/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (115/32) (7895/1048576) (by norm_num) hx23
  have hc23 : (-902796223/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8961915533/10000000000) := cos_encl2 _ (115/32) (isub (-902796223/1000000000) (-8961915533/10000000000) (imul_py (-2248766591/2500000000) (-8994811399/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-16447933/5000000000) (16447933/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-88735943/200000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-268826309/625000000) := sin_encl2 _ (115/32) (iadd (-88735943/200000000) (-268826309/625000000) (imul_py (-546133871/1250000000) (-2184473563/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-33863091/5000000000) (33863091/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-941230837/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1845939063/10000000000) := imul_px (-941230837/5000000000) (-1845939063/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-115642107/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-885948069/10000000000) := imul_px (-115642107/1250000000) (-885948069/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-109435119/39062500) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-27217866877/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (30398595493/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (15619245569/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3811467/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3827573/1048576) := imul_nn (3811467/1048576) (3827573/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1865/512) (8053/1048576) (by norm_num) hx24
  have hc24 : (-2201995687/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4366976049/5000000000) := cos_encl2 _ (1865/512) (isub (-2201995687/2500000000) (-4366976049/5000000000) (imul_py (-8771096757/10000000000) (-8770838089/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-36885991/10000000000) (36885991/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4870262873/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-591924781/1250000000) := sin_encl2 _ (1865/512) (iadd (-4870262873/10000000000) (-591924781/1250000000) (imul_py (-2401450691/5000000000) (-4802759739/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-67361491/10000000000) (67361491/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-898961533/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-176081381/1000000000) := imul_px (-898961533/5000000000) (-176081381/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (-994138863/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-95468289/1000000000) := imul_px (-994138863/10000000000) (-95468289/1000000000) hp24 hs24 (by norm_num)
  have hS24 : (-2981331353/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28978680687/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (2940445663/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (3785476031/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (482509/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (484531/131072) := imul_nn (482509/131072) (484531/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7555/2048) (1011/131072) (by norm_num) hx25
  have hc25 : (-8579094587/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-531159587/625000000) := cos_encl2 _ (7555/2048) (isub (-8579094587/10000000000) (-531159587/625000000) (imul_py (-8538950997/10000000000) (-4269348491/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-4014359/1000000000) (4014359/1000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-527031519/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-128460827/250000000) := sin_encl2 _ (7555/2048) (iadd (-527031519/1000000000) (-128460827/250000000) (imul_py (-2602225773/5000000000) (-1301074181/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-16465911/2500000000) (16465911/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-34316407/200000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-335694261/2000000000) := imul_px (-34316407/200000000) (-335694261/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-527031959/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-253711193/2500000000) := imul_px (-527031959/5000000000) (-253711193/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-788228347/250000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-3832143999/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (3543799089/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (7317240869/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (3907049/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3923479/1048576) := imul_nn (3907049/1048576) (3923479/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7647/2048) (8215/1048576) (by norm_num) hx26
  have hc26 : (-8340358621/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8252630067/10000000000) := cos_encl2 _ (7647/2048) (isub (-8340358621/10000000000) (-8252630067/10000000000) (imul_py (-8296621653/10000000000) (-1659273407/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-5467121/1250000000) (5467121/1250000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-5647657233/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-2758743613/5000000000) := sin_encl2 _ (7647/2048) (iadd (-5647657233/10000000000) (-2758743613/5000000000) (imul_py (-2791328947/5000000000) (-1116497313/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-64999339/10000000000) (64999339/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-408920003/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1598004801/10000000000) := imul_px (-408920003/2500000000) (-1598004801/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-138449683/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-106838317/1000000000) := imul_px (-138449683/1250000000) (-106838317/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (-8291203473/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-32255156793/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1702674703/625000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (14100290153/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1976363/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1984469/524288) := imul_nn (1976363/524288) (1984469/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (967/256) (4053/524288) (by norm_num) hx27
  have hc27 : (-4046080793/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-8000116709/10000000000) := cos_encl2 _ (967/256) (isub (-4046080793/5000000000) (-8000116709/10000000000) (imul_py (-50289121/62500000) (-1609203787/2000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-22951113/5000000000) (22951113/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1200004363/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-587544143/1000000000) := sin_encl2 _ (967/256) (iadd (-1200004363/2000000000) (-587544143/1000000000) (imul_py (-1187564067/2000000000) (-593764291/1000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-1555037/250000000) (1555037/250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1557338321/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1519927263/10000000000) := imul_px (-1557338321/10000000000) (-1519927263/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1154705551/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1116264167/10000000000) := imul_px (-1154705551/10000000000) (-1116264167/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34722152213/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-4221885507/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (26088089697/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (27084316139/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (3995983/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4012721/1048576) := imul_nn (3995983/1048576) (4012721/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7821/2048) (8369/1048576) (by norm_num) hx28
  have hc28 : (-7842973539/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1548538939/2000000000) := cos_encl2 _ (7821/2048) (isub (-7842973539/10000000000) (-1548538939/2000000000) (imul_py (-7792958223/10000000000) (-7792710011/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-12503829/2500000000) (12503829/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-791095021/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6204164691/10000000000) := sin_encl2 _ (7821/2048) (iadd (-791095021/1250000000) (-6204164691/10000000000) (imul_py (-6266562227/10000000000) (-783295329/1250000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-62197941/10000000000) (62197941/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-370545927/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-72215401/500000000) := imul_px (-370545927/2500000000) (-72215401/500000000) hp28 hc28 (by norm_num)
  have hi28 : (-14950301/125000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-144664183/1250000000) := imul_px (-14950301/125000000) (-144664183/1250000000) hp28 hs28 (by norm_num)
  have hS28 : (-36204335921/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-8804848019/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (24892065617/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1037080107/400000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4038427/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4055269/1048576) := imul_nn (4038427/1048576) (4055269/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (247/64) (8421/1048576) (by norm_num) hx29
  have hc29 : (-948185263/1250000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3739799153/5000000000) := cos_encl2 _ (247/64) (isub (-948185263/1250000000) (-3739799153/5000000000) (imul_py (-7532661661/10000000000) (-7532418749/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-52820443/10000000000) (52820443/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-6637652061/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3258225993/5000000000) := sin_encl2 _ (247/64) (iadd (-6637652061/10000000000) (-3258225993/5000000000) (imul_py (-6577158073/10000000000) (-3288472987/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-15123497/2500000000) (15123497/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-70429483/500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-274155201/2000000000) := imul_px (-70429483/500000000) (-274155201/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-308145479/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-149282683/1250000000) := imul_px (-308145479/2500000000) (-149282683/1250000000) hp29 hs29 (by norm_num)
  have hS29 : (-37612925581/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36590168081/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (23659483701/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (24732741211/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (1019697/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1023951/262144) := imul_nn (1019697/262144) (1023951/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7983/2048) (2127/262144) (by norm_num) hx30
  have hc30 : (-1832273957/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7217489443/10000000000) := cos_encl2 _ (7983/2048) (isub (-1832273957/2500000000) (-7217489443/10000000000) (imul_py (-7273412347/10000000000) (-1818293231/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-55683481/10000000000) (55683481/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3460887657/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1700879623/2500000000) := sin_encl2 _ (7983/2048) (iadd (-3460887657/5000000000) (-1700879623/2500000000) (imul_py (-428922491/625000000) (-137250679/200000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-29507729/5000000000) (29507729/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-669052387/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1300334631/10000000000) := imul_px (-669052387/5000000000) (-1300334631/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1263738503/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-306437951/2500000000) := imul_px (-1263738503/10000000000) (-306437951/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-7790206071/2000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-4736312839/1250000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (11197872599/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (23506989407/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (2059075/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2067645/524288) := imul_nn (2059075/524288) (2067645/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (2015/512) (4285/524288) (by norm_num) hx31
  have hc31 : (-706859337/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3475895509/5000000000) := cos_encl2 _ (2015/512) (isub (-706859337/1000000000) (-3475895509/5000000000) (imul_py (-7010309263/10000000000) (-56080601/80000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-58284107/10000000000) (58284107/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7188603899/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5526387/7812500) := sin_encl2 _ (2015/512) (iadd (-7188603899/10000000000) (-5526387/7812500) (imul_py (-7131308719/10000000000) (-356553527/500000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-2864759/500000000) (2864759/500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1269557713/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1231940789/10000000000) := imul_px (-1269557713/10000000000) (-1231940789/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-258222451/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-626778939/5000000000) := imul_px (-258222451/2000000000) (-626778939/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-10055147017/2500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-39122443501/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (21104632943/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (22253431529/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4156487/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4173753/1048576) := imul_nn (4156487/1048576) (4173753/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8135/2048) (8633/1048576) (by norm_num) hx32
  have hc32 : (-340264871/500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6683496103/10000000000) := cos_encl2 _ (8135/2048) (isub (-340264871/500000000) (-6683496103/10000000000) (imul_py (-3372255527/5000000000) (-6744282469/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-30393183/5000000000) (30393183/5000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1859680797/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-7327416887/10000000000) := sin_encl2 _ (8135/2048) (iadd (-1859680797/2500000000) (-7327416887/10000000000) (imul_py (-7383195153/10000000000) (-3691472461/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-11105607/2000000000) (11105607/2000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1203018881/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1165597947/10000000000) := imul_px (-1203018881/10000000000) (-1165597947/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-657496939/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-159737171/1250000000) := imul_px (-657496939/5000000000) (-159737171/1250000000) hp32 hs32 (by norm_num)
  have hS32 : (-41423606949/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-5036005181/1250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (3957927813/2000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (20975534161/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4193389/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4210579/1048576) := imul_nn (4193389/1048576) (4210579/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8207/2048) (8595/1048576) (by norm_num) hx33
  have hc33 : (-1635814021/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-256727569/400000000) := cos_encl2 _ (8207/2048) (isub (-1635814021/2500000000) (-256727569/400000000) (imul_py (-3240415757/5000000000) (-1296122759/2000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-6242457/1000000000) (6242457/1000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-1533763621/2000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-3781158851/5000000000) := sin_encl2 _ (8207/2048) (iadd (-1533763621/2000000000) (-3781158851/5000000000) (imul_py (-304627833/400000000) (-3807719991/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-1328057/250000000) (1328057/250000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-569517841/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-68881649/625000000) := imul_px (-569517841/5000000000) (-68881649/625000000) hp33 hc33 (by norm_num)
  have hi33 : (-1334971053/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1298571657/10000000000) := imul_px (-1334971053/10000000000) (-1298571657/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-42562642631/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-5173768479/1250000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (4613667003/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (2459620313/1250000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2065/512) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4147/1024) := imul_nn (2065/512) (4147/1024) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8277/2048) (17/2048) (by norm_num) hx34
  have hc34 : (-1256362503/2000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1537890747/2500000000) := cos_encl2 _ (8277/2048) (isub (-1256362503/2000000000) (-1537890747/2500000000) (imul_py (-6216794841/10000000000) (-3108290331/5000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-32508837/5000000000) (32508837/5000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7884321659/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-7780843299/10000000000) := sin_encl2 _ (8277/2048) (iadd (-7884321659/10000000000) (-7780843299/10000000000) (imul_py (-1958179351/2500000000) (-3916223777/5000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-10320851/2000000000) (10320851/2000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-53866139/500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-52027539/500000000) := imul_px (-53866139/500000000) (-52027539/500000000) hp34 hc34 (by norm_num)
  have hi34 : (-1352151041/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1316147227/10000000000) := imul_px (-1352151041/10000000000) (-1316147227/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-43639965411/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-10607674653/2500000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (17102516971/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (18360815277/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (1065961/262144) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (1070359/262144) := imul_nn (1065961/262144) (1070359/262144) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8345/2048) (2199/262144) (by norm_num) hx35
  have hc35 : (-60207453/100000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2942868017/5000000000) := cos_encl2 _ (8345/2048) (isub (-60207453/100000000) (-2942868017/5000000000) (imul_py (-2976672699/5000000000) (-93017749/156250000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-33699951/5000000000) (33699951/5000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1010589883/1250000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-124758701/156250000) := sin_encl2 _ (8345/2048) (iadd (-1010589883/1250000000) (-124758701/156250000) (imul_py (-8034779311/10000000000) (-8034496617/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-49939753/10000000000) (49939753/10000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-127211593/1250000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-981148721/10000000000) := imul_px (-127211593/1250000000) (-981148721/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-683284171/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-665510457/5000000000) := imul_px (-683284171/5000000000) (-665510457/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-8931531631/2000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-43411847333/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (15735948629/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (17029794363/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (134297/32768) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (134855/32768) := imul_nn (134297/32768) (134855/32768) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8411/2048) (279/32768) (by norm_num) hx36
  have hc36 : (-360085927/625000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-702643793/1250000000) := cos_encl2 _ (8411/2048) (isub (-360085927/625000000) (-702643793/1250000000) (imul_py (-2845682869/5000000000) (-2845579719/5000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-35004547/5000000000) (35004547/5000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8270888647/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-326946937/400000000) := sin_encl2 _ (8411/2048) (iadd (-8270888647/10000000000) (-326946937/400000000) (imul_py (-4111215029/5000000000) (-4111066007/5000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-48458589/10000000000) (48458589/10000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-48011497/500000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-115479321/1250000000) := imul_px (-48011497/500000000) (-115479321/1250000000) hp36 hc36 (by norm_num)
  have hi36 : (-43077581/312500000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1343341059/10000000000) := imul_px (-43077581/312500000) (-1343341059/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-9123577619/2000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-44335681901/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (14357466037/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1960806663/1250000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4330605/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4348819/1048576) := imul_nn (4330605/1048576) (4348819/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2119/512) (9107/1048576) (by norm_num) hx37
  have hc37 : (-687565351/1250000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-107088549/200000000) := cos_encl2 _ (2119/512) (isub (-687565351/1250000000) (-107088549/200000000) (imul_py (-2713788741/5000000000) (-678421597/1250000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-36472663/5000000000) (36472663/5000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8446032063/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4175718527/5000000000) := sin_encl2 _ (2119/512) (iadd (-8446032063/10000000000) (-4175718527/5000000000) (imul_py (-524930809/625000000) (-8398576173/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-47139119/10000000000) (47139119/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-452140629/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-433966337/5000000000) := imul_px (-452140629/5000000000) (-433966337/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1388520467/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-169217091/1250000000) := imul_px (-1388520467/10000000000) (-169217091/1250000000) hp37 hs37 (by norm_num)
  have hS37 : (-46522169353/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-1808144583/400000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1296894557/1000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (447897393/312500000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4362443/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4380469/1048576) := imul_nn (4362443/1048576) (4380469/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4269/1024) (9013/1048576) (by norm_num) hx38
  have hc38 : (-1048887491/2000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-101942071/200000000) := cos_encl2 _ (4269/1024) (isub (-1048887491/2000000000) (-101942071/200000000) (imul_py (-1292716503/2500000000) (-5170674993/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-73571443/10000000000) (73571443/10000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-8603776863/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8514568657/10000000000) := sin_encl2 _ (4269/1024) (iadd (-8603776863/10000000000) (-8514568657/10000000000) (imul_py (-1069916357/1250000000) (-1069876833/1250000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-44446007/10000000000) (44446007/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-425380389/5000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-815192483/10000000000) := imul_px (-425380389/5000000000) (-815192483/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1395718027/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-680878101/5000000000) := imul_px (-1395718027/10000000000) (-680878101/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-47372930131/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-23009403529/5000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (11573227543/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (6485480187/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4393627/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4411749/1048576) := imul_nn (4393627/1048576) (4411749/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8599/2048) (9061/1048576) (by norm_num) hx39
  have hc39 : (-1247232581/2500000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-2419112297/5000000000) := cos_encl2 _ (8599/2048) (isub (-1247232581/2500000000) (-2419112297/5000000000) (imul_py (-4913669187/10000000000) (-4913485731/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-75261137/10000000000) (75261137/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-4375993449/5000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4333370651/5000000000) := sin_encl2 _ (8599/2048) (iadd (-4375993449/5000000000) (-4333370651/5000000000) (imul_py (-272172709/312500000) (-1088650189/1250000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-4246021/1000000000) (4246021/1000000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-798868909/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-190931787/2500000000) := imul_px (-798868909/10000000000) (-190931787/2500000000) hp39 hc39 (by norm_num)
  have hi39 : (-175180093/1250000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1368069111/10000000000) := imul_px (-175180093/1250000000) (-1368069111/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-18817109/3906250) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-23391267103/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (10171786799/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (11602891263/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4424105/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4442711/1048576) := imul_nn (4424105/1048576) (4442711/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8659/2048) (9303/1048576) (by norm_num) hx40
  have hc40 : (-29593439/62500000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1144434227/2500000000) := cos_encl2 _ (8659/2048) (isub (-29593439/62500000) (-1144434227/2500000000) (imul_py (-931287041/2000000000) (-4656251943/10000000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-15703007/2000000000) (15703007/2000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-1778207167/2000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4404031727/5000000000) := sin_encl2 _ (8659/2048) (iadd (-1778207167/2000000000) (-4404031727/5000000000) (imul_py (-553107737/625000000) (-8849375497/10000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-41312043/10000000000) (41312043/10000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-748661999/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-356724089/5000000000) := imul_px (-748661999/10000000000) (-356724089/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1405797383/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-686375927/5000000000) := imul_px (-1405797383/10000000000) (-686375927/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-48920461039/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-2968498899/625000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1095748677/1250000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (10230139409/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4453211/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4471973/1048576) := imul_nn (4453211/1048576) (4471973/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (2179/512) (9381/1048576) (by norm_num) hx41
  have hc41 : (-2244329901/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-216393973/500000000) := cos_encl2 _ (2179/512) (isub (-2244329901/5000000000) (-216393973/500000000) (imul_py (-4408357841/10000000000) (-4408181421/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-80301961/10000000000) (80301961/10000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9015316753/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1117009939/1250000000) := sin_encl2 _ (2179/512) (iadd (-9015316753/10000000000) (-1117009939/1250000000) (imul_py (-8975877737/10000000000) (-140242477/156250000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-4929877/1250000000) (4929877/1250000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-8762643/125000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-666166531/10000000000) := imul_px (-8762643/125000000) (-666166531/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1407957041/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1375481259/10000000000) := imul_px (-1407957041/10000000000) (-1375481259/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-49621472479/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-9632429783/2000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (58864259/80000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (177093163/200000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (8755/2048) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (8791/2048) := imul_nn (8755/2048) (8791/2048) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8773/2048) (9/1024) (by norm_num) hx42
  have hc42 : (-4236803107/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-254798007/625000000) := cos_encl2 _ (8773/2048) (isub (-4236803107/10000000000) (-254798007/625000000) (imul_py (-4156865887/10000000000) (-1039176333/2500000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-3996861/500000000) (3996861/500000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-4565807087/5000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-566137061/625000000) := sin_encl2 _ (8773/2048) (iadd (-4565807087/5000000000) (-566137061/625000000) (imul_py (-9095079219/10000000000) (-9094727931/10000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-7306991/2000000000) (7306991/2000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-653753511/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-19373147/312500000) := imul_px (-653753511/10000000000) (-19373147/312500000) hp42 hc42 (by norm_num)
  have hi42 : (-1409039947/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-688724791/5000000000) := imul_px (-1409039947/10000000000) (-688724791/5000000000) hp42 hs42 (by norm_num)
  have hS42 : (-5027522599/1000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-48782089619/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (1487248107/2500000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (934651071/1250000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (281909/65536) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (283083/65536) := imul_nn (281909/65536) (283083/65536) hT hL43 (by norm_num)
  have hd43 := dtrig _ (2207/512) (587/65536) (by norm_num) hx43
  have hc43 : (-1996788963/5000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1914276313/5000000000) := cos_encl2 _ (2207/512) (isub (-1996788963/5000000000) (-1914276313/5000000000) (imul_py (-3911143721/10000000000) (-3910986831/10000000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-16486841/2000000000) (16486841/2000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9238452581/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4584009941/5000000000) := sin_encl2 _ (2207/512) (iadd (-9238452581/10000000000) (-4584009941/5000000000) (imul_py (-9203420821/10000000000) (-4601525821/5000000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-437897/125000000) (437897/125000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-609015531/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-35958311/625000000) := imul_px (-609015531/10000000000) (-35958311/625000000) hp43 hc43 (by norm_num)
  have hi43 : (-1408852213/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-344429389/2500000000) := imul_px (-1408852213/10000000000) (-344429389/2500000000) hp43 hs43 (by norm_num)
  have hS43 : (-50884241521/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-9871484519/2000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (908028043/2000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (1524872753/2500000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1134539/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1139253/262144) := imul_nn (1134539/262144) (1139253/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (4441/1024) (2357/262144) (by norm_num) hx44
  have hc44 : (-3750792563/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-716669451/2000000000) := cos_encl2 _ (4441/1024) (isub (-3750792563/10000000000) (-716669451/2000000000) (imul_py (-146685761/400000000) (-3666995793/10000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-41824269/5000000000) (41824269/5000000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-1867261571/2000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-1853997489/2000000000) := sin_encl2 _ (4441/1024) (iadd (-1867261571/2000000000) (-1853997489/2000000000) (imul_py (-9303335677/10000000000) (-9302959623/10000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-16486089/5000000000) (16486089/5000000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-565453819/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-532282647/10000000000) := imul_px (-565453819/10000000000) (-532282647/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-351875693/2500000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-688497807/5000000000) := imul_px (-351875693/2500000000) (-688497807/5000000000) hp44 hs44 (by norm_num)
  have hS44 : (-2572484767/500000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-24944852621/5000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (3132637443/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (2361247699/5000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (4565363/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4584077/1048576) := imul_nn (4565363/1048576) (4584077/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (8935/2048) (9357/1048576) (by norm_num) hx45
  have hc45 : (-701804081/2000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-3341208899/10000000000) := cos_encl2 _ (8935/2048) (isub (-701804081/2000000000) (-3341208899/10000000000) (imul_py (-3425182839/10000000000) (-685009293/2000000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-41918783/5000000000) (41918783/5000000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-4712838177/5000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-9364172841/10000000000) := sin_encl2 _ (8935/2048) (iadd (-4712838177/5000000000) (-9364172841/10000000000) (imul_py (-939511163/1000000000) (-1878947513/2000000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-7641181/2500000000) (7641181/2500000000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-13077359/250000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-122681499/2500000000) := imul_px (-13077359/250000000) (-122681499/2500000000) hp45 hc45 (by norm_num)
  have hi45 : (-281019633/2000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-34383087/250000000) := imul_px (-281019633/2000000000) (-34383087/250000000) hp45 hs45 (by norm_num)
  have hS45 : (-519727897/100000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-25190215619/5000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (863769639/5000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (1673585959/5000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4591723/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4610965/1048576) := imul_nn (4591723/1048576) (4610965/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (8987/2048) (9621/1048576) (by norm_num) hx46
  have hc46 : (-818132437/2500000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-619689909/2000000000) := cos_encl2 _ (8987/2048) (isub (-818132437/2500000000) (-619689909/2000000000) (imul_py (-796389173/2500000000) (-3185422601/10000000000) pt132.1 hd46.1 (by norm_num)) (imul_nx (-679477/78125000) (679477/78125000) pt132.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-297133437/312500000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9449414099/10000000000) := sin_encl2 _ (8987/2048) (iadd (-297133437/312500000) (-9449414099/10000000000) (imul_py (-9479041543/10000000000) (-473932127/500000000) pt132.2 hd46.1 (by norm_num)) (imul_nx (-29228441/10000000000) (29228441/10000000000) pt132.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-482508667/10000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-450059469/10000000000) := imul_px (-482508667/10000000000) (-450059469/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-1401919317/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1372556897/10000000000) := imul_px (-1401919317/10000000000) (-1372556897/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-52455298367/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-50830490707/10000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (325619961/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (1974615021/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (4617447/1048576) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (4636441/1048576) := imul_nn (4617447/1048576) (4636441/1048576) hT hL47 (by norm_num)
  have hd47 := dtrig _ (9037/2048) (9497/1048576) (by norm_num) hx47
  have hc47 : (-607947857/2000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-8957989/31250000) := cos_encl2 _ (9037/2048) (isub (-607947857/2000000000) (-8957989/31250000) (imul_py (-1476604223/5000000000) (-2953087319/10000000000) pt135.1 hd47.1 (by norm_num)) (imul_nx (-86530839/10000000000) (86530839/10000000000) pt135.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-1916145741/2000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-9526842163/10000000000) := sin_encl2 _ (9037/2048) (iadd (-1916145741/2000000000) (-9526842163/10000000000) (imul_py (-9553981363/10000000000) (-1910717901/2000000000) pt135.2 hd47.1 (by norm_num)) (imul_nx (-13373671/5000000000) (13373671/5000000000) pt135.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-110848001/2500000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-82377659/2000000000) := imul_px (-110848001/2500000000) (-82377659/2000000000) hp47 hc47 (by norm_num)
  have hi47 : (-1397494357/10000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-684444003/5000000000) := imul_px (-1397494357/10000000000) (-684444003/5000000000) hp47 hs47 (by norm_num)
  have hS47 : (-52898690371/10000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-25621189501/5000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-267968599/2500000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (121145403/2000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (2321135/524288) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (2330897/524288) := imul_nn (2321135/524288) (2330897/524288) hT hL48 (by norm_num)
  have hd48 := dtrig _ (4543/1024) (4881/524288) (by norm_num) hx48
  have hc48 : (-14066881/50000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-263410287/1000000000) := cos_encl2 _ (4543/1024) (isub (-14066881/50000000) (-263410287/1000000000) (imul_py (-544759711/2000000000) (-544736103/2000000000) pt138.1 hd48.1 (by norm_num)) (imul_nx (-17915529/2000000000) (17915529/2000000000) pt138.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-602953497/625000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-9596123107/10000000000) := sin_encl2 _ (4543/1024) (iadd (-602953497/625000000) (-9596123107/10000000000) (imul_py (-9621898017/10000000000) (-4810740521/5000000000) pt138.2 hd48.1 (by norm_num)) (imul_nx (-5071587/2000000000) (5071587/2000000000) pt138.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-406076289/10000000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-46811697/1250000000) := imul_px (-406076289/10000000000) (-46811697/1250000000) hp48 hc48 (by norm_num)
  have hi48 : (-348115717/2500000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-170536547/1250000000) := imul_px (-348115717/2500000000) (-170536547/1250000000) hp48 hs48 (by norm_num)
  have hS48 : (-2665238333/500000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-25808436289/5000000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-154021079/625000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-758565361/10000000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (2333747/524288) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (2343373/524288) := imul_nn (2333747/524288) (2343373/524288) hT hL49 (by norm_num)
  have hd49 := dtrig _ (9135/2048) (4813/524288) (by norm_num) hx49
  have hc49 : (-645433031/2500000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-2403821871/10000000000) := cos_encl2 _ (9135/2048) (isub (-645433031/2500000000) (-2403821871/10000000000) (imul_py (-1246414759/5000000000) (-2492724477/10000000000) pt141.1 hd49.1 (by norm_num)) (imul_nx (-44451303/5000000000) (44451303/5000000000) pt141.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-2426797823/2500000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-966101453/1000000000) := sin_encl2 _ (9135/2048) (iadd (-2426797823/2500000000) (-966101453/1000000000) (imul_py (-1936861389/2000000000) (-9683898877/10000000000) pt141.2 hd49.1 (by norm_num)) (imul_nx (-22884347/10000000000) (22884347/10000000000) pt141.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-73763863/2000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-338221707/10000000000) := imul_px (-73763863/2000000000) (-338221707/10000000000) hp49 hc49 (by norm_num)
  have hi49 : (-1386743267/10000000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-13593207/100000000) := imul_px (-1386743267/10000000000) (-13593207/100000000) hp49 hs49 (by norm_num)
  have hS49 : (-2146943439/400000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-10391018857/2000000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-3851080531/10000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-2117886061/10000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (586427/131072) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (588869/131072) := imul_nn (586427/131072) (588869/131072) hT hL50 (by norm_num)
  have hd50 := dtrig _ (4591/1024) (1221/131072) (by norm_num) hx50
  have hc50 : (-1180334263/5000000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-2179123643/10000000000) := cos_encl2 _ (4591/1024) (isub (-1180334263/5000000000) (-2179123643/10000000000) (imul_py (-2269945331/10000000000) (-1134923419/5000000000) pt144.1 hd50.1 (by norm_num)) (imul_nx (-18144639/2000000000) (18144639/2000000000) pt144.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-488005299/500000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-9717392103/10000000000) := sin_encl2 _ (4591/1024) (iadd (-488005299/500000000) (-9717392103/10000000000) (imul_py (-389558413/400000000) (-4869268879/5000000000) pt144.2 hd50.1 (by norm_num)) (imul_nx (-4229131/2000000000) (4229131/2000000000) pt144.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-333849277/10000000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-303500723/10000000000) := imul_px (-333849277/10000000000) (-303500723/10000000000) hp50 hc50 (by norm_num)
  have hi50 : (-690144399/5000000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-270680881/2000000000) := imul_px (-690144399/5000000000) (-270680881/2000000000) hp50 hs50 (by norm_num)
  have hS50 : (-13501858813/2500000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-816540547/156250000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-5231369329/10000000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-1735645233/5000000000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (4715473/1048576) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (4735023/1048576) := imul_nn (4715473/1048576) (4735023/1048576) hT hL51 (by norm_num)
  have hd51 := dtrig _ (9229/2048) (9775/1048576) (by norm_num) hx51
  have hc51 : (-2137115577/10000000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-195452691/1000000000) := cos_encl2 _ (9229/2048) (isub (-2137115577/10000000000) (-195452691/1000000000) (imul_py (-511466423/2500000000) (-409155359/2000000000) pt147.1 hd51.1 (by norm_num)) (imul_nx (-18249977/2000000000) (18249977/2000000000) pt147.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-1961511329/2000000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-4884493759/5000000000) := sin_encl2 _ (9229/2048) (iadd (-1961511329/2000000000) (-4884493759/5000000000) (imul_py (-1223560593/1250000000) (-9788059419/10000000000) pt147.2 hd51.1 (by norm_num)) (imul_nx (-19071901/10000000000) (19071901/10000000000) pt147.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-149628201/5000000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-53903357/2000000000) := imul_px (-149628201/5000000000) (-53903357/2000000000) hp51 hc51 (by norm_num)
  have hi51 : (-274666859/2000000000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-21048141/156250000) := imul_px (-274666859/2000000000) (-21048141/156250000) hp51 hs51 (by norm_num)
  have hS51 : (-27153345827/5000000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-52528111793/10000000000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-825587953/1250000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-481837149/1000000000) := SI_step 50 hI50 hi51 (by norm_num)
  have e1 := imul_nx (26058867959/10000000000) (27153345827/10000000000) hM hS51 (by norm_num)
  have e2 := imul_px (-7585089319/10000000000) (-5511012391/10000000000) hT hI51 (by norm_num)
  have e3 := icmul (-7631038251/5000000000) (-2749071207/2000000000) (((51:ℕ)):ℝ) (by positivity) hr51 (by norm_num)
  have hPR : (1605851069/5000000000) ≤ PRe 51 σ t ∧ PRe 51 σ t ≤ (7896977401/10000000000) := iadd (1605851069/5000000000) (7896977401/10000000000) (iadd (230922233/125000000) (5410583359/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-62367841197/10000000000) (-60079027863/10000000000) hT hS51 (by norm_num)
  have f2 := imul_nx (2390363981/10000000000) (825587953/2500000000) hM hI51 (by norm_num)
  have f3 := icmul (-14008009809/2000000000) (-1073455191/156250000) (((51:ℕ)):ℝ) (by positivity) hi51 (by norm_num)
  have hPI : (606187843/2000000000) ≤ PIm 51 σ t ∧ PIm 51 σ t ≤ (7570657201/10000000000) := isub (606187843/2000000000) (7570657201/10000000000) (isub (-65670193009/10000000000) (-15617347961/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1605851069/5000000000)^2 ≤ PRe 51 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (606187843/2000000000)^2 ≤ PIm 51 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 51 σ t (1/2) (129/256) (147/128) (2349283/16777216) (1605851069/5000000000) (606187843/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp51.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨42, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp150 rp151 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (614948701/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (123737749/250000000) := imul_nn (614948701/1250000000) (123737749/250000000) hp2 hc2 (by norm_num)
  have hi2 : (500960259/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2519735167/5000000000) := imul_nn (500960259/1000000000) (2519735167/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1864948701/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (373737749/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (500960259/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2519735167/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp152 rp153 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1739547517/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (888511071/5000000000) := imul_nn (1739547517/10000000000) (888511071/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1360955871/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (109538283/200000000) := imul_nn (1360955871/2500000000) (109538283/200000000) hp3 hs3 (by norm_num)
  have hS3 : (133273097/80000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8363266051/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5226713037/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2629096121/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp154 rp155 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-106235069/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2923619/400000000) := imul_px (-106235069/10000000000) (-2923619/400000000) hp4 hc4 (by norm_num)
  have hi4 : (4945010151/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4972482459/10000000000) := imul_nn (4945010151/10000000000) (4972482459/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2069112757/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16653441627/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (615937449/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15488866943/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp156 rp157 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-9523679/78125000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-588973293/5000000000) := imul_px (-9523679/78125000) (-588973293/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4246865563/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (214156943/500000000) := imul_nn (4246865563/10000000000) (214156943/500000000) hp5 hs5 (by norm_num)
  have hS5 : (1916733893/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15475495041/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4911325447/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19772005803/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp158 rp159 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-949140537/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-370748001/2000000000) := imul_px (-949140537/5000000000) (-370748001/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (711427099/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3598673631/10000000000) := imul_nn (711427099/2000000000) (3598673631/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1343559007/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3405438759/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23202437283/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11685339717/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp160 rp161 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-231155997/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2265919553/10000000000) := imul_px (-231155997/1000000000) (-2265919553/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2931777767/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2976128483/10000000000) := imul_nn (2931777767/10000000000) (2976128483/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (111240301/100000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11355835483/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (522684301/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26346807917/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp162 rp163 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2557988443/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1256813349/5000000000) := imul_px (-2557988443/10000000000) (-1256813349/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2379638609/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (484846771/2000000000) := imul_nn (2379638609/10000000000) (484846771/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (8566041657/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1768441757/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28513853659/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7192760443/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp164 rp165 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2693201251/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2649829993/10000000000) := imul_px (-2693201251/10000000000) (-2649829993/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1899062759/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1943949427/10000000000) := imul_nn (1899062759/10000000000) (1943949427/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2936420203/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (774047349/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15206458209/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30714991199/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp166 rp167 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-688767223/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-678416371/2500000000) := imul_px (-688767223/2500000000) (-678416371/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (185057909/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (95281973/625000000) := imul_nn (185057909/1250000000) (95281973/625000000) hp10 hs10 (by norm_num)
  have hS10 : (1558885757/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (869678327/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3189337969/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32239502767/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2765292449/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-340791169/1250000000) := imul_px (-2765292449/10000000000) (-340791169/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1118899207/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (580688817/5000000000) := imul_nn (1118899207/10000000000) (580688817/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (70495813/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (188095989/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33012278897/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33400880401/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp170 rp171 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2741646181/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2705228929/10000000000) := imul_px (-2741646181/10000000000) (-2705228929/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (401293181/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (843450891/10000000000) := imul_nn (401293181/5000000000) (843450891/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-597291779/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1952844973/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33814865259/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8561082823/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-33667251/125000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-106386909/400000000) := imul_px (-33667251/125000000) (-106386909/400000000) hp13 hc13 (by norm_num)
  have hi13 : (529171427/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (28401751/500000000) := imul_nn (529171427/10000000000) (28401751/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1270636799/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2306258849/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17172018343/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4351545789/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp174 rp175 h1 h2
  have hx14 : (3164639/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3178017/1048576) := imul_nn (3164639/1048576) (3178017/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3097/1024) (6689/1048576) (by norm_num) hx14
  have hc14 : (-621180143/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9923764459/10000000000) := cos_encl2 _ (3097/1024) (isub (-621180143/625000000) (-9923764459/10000000000) (imul_py (-993142441/1000000000) (-9931222337/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-3728939/5000000000) (3728939/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (552864271/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232459977/10000000000) := sin_encl2 _ (3097/1024) (iadd (552864271/5000000000) (1232459977/10000000000) (imul_nn (233816473/2000000000) (584553077/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63353823/10000000000) (63353823/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1314518593/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2598113019/10000000000) := imul_px (-1314518593/5000000000) (-2598113019/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (289487697/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (65202163/2000000000) := imul_nn (289487697/10000000000) (65202163/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3855792191/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7210630717/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34633524383/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35138377127/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp176 rp177 h1 h2
  have hx15 : (811861/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (815275/262144) := imul_nn (811861/262144) (815275/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1589/512) (1707/262144) (by norm_num) hx15
  have hc15 : (-1999046087/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9990060859/10000000000) := cos_encl2 _ (1589/512) (isub (-1999046087/2000000000) (-9990060859/10000000000) (imul_py (-1249093947/1250000000) (-4996269859/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2478859/10000000000) (2478859/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (315600527/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (89149593/2000000000) := sin_encl2 _ (1589/512) (iadd (315600527/10000000000) (89149593/2000000000) (imul_nn (38067021/1000000000) (190339141/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-65069683/10000000000) (65069683/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1276801417/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1262711179/5000000000) := imul_px (-1276801417/5000000000) (-1262711179/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (39890879/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (113880643/10000000000) := imul_nn (39890879/5000000000) (113880643/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-641574201/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-389442123/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34713306141/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3525225777/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp178 rp179 h1 h2
  have hx16 : (1662595/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1669501/524288) := imul_nn (1662595/524288) (1669501/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1627/512) (3453/524288) (by norm_num) hx16
  have hc16 : (-4997924697/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4995436523/5000000000) := cos_encl2 _ (1627/512) (isub (-4997924697/5000000000) (-4995436523/5000000000) (imul_py (-9993469591/10000000000) (-9993252849/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-2379803/10000000000) (2379803/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-427156277/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-295512961/10000000000) := sin_encl2 _ (1627/512) (iadd (-427156277/10000000000) (-295512961/10000000000) (imul_py (-180669269/5000000000) (-3613307/100000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65817739/10000000000) (65817739/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2472045339/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2444195693/10000000000) := imul_px (-2472045339/10000000000) (-2444195693/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-21127763/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-36147567/5000000000) := imul_px (-21127763/2000000000) (-36147567/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2547446511/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-190316387/156250000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17303833663/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8794990659/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp180 rp181 h1 h2
  have hx17 : (212361/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (213239/65536) := imul_nn (212361/65536) (213239/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3325/1024) (439/65536) (by norm_num) hx17
  have hc17 : (-1990295263/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-62107177/62500000) := cos_encl2 _ (3325/1024) (isub (-1990295263/2000000000) (-62107177/62500000) (imul_py (-9944423873/10000000000) (-4972100381/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3526221/5000000000) (3526221/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1119435653/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-986184427/10000000000) := sin_encl2 _ (3325/1024) (iadd (-1119435653/10000000000) (-986184427/10000000000) (imul_py (-1052821851/10000000000) (-1052798229/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33306901/5000000000) (33306901/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2387024559/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-294668829/1250000000) := imul_px (-2387024559/10000000000) (-294668829/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (-134257487/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-116974327/5000000000) := imul_px (-134257487/5000000000) (-116974327/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7562128557/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-72687997/50000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1073098511/312500000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (17473006991/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp182 rp183 h1 h2
  have hx18 : (216635/65536) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (217541/65536) := imul_nn (216635/65536) (217541/65536) hT hL18 (by norm_num)
  have hd18 := dtrig _ (53/16) (453/65536) (by norm_num) hx18
  have hc18 : (-2466516157/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4921158521/5000000000) := cos_encl2 _ (53/16) (isub (-2466516157/2500000000) (-4921158521/5000000000) (imul_py (-9854308543/10000000000) (-9854073127/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2351217/2000000000) (2351217/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-442220181/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-51019049/312500000) := sin_encl2 _ (53/16) (iadd (-442220181/2500000000) (-51019049/312500000) (imul_py (-850382731/5000000000) (-170072483/1000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34057631/5000000000) (34057631/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-229934741/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-283507161/1250000000) := imul_px (-229934741/1000000000) (-283507161/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (-206124299/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-376217511/10000000000) := imul_px (-206124299/5000000000) (-376217511/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4355901131/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1050353543/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (16963451877/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (34569796471/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp184 rp185 h1 h2
  have hx19 : (3531099/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3545765/1048576) := imul_nn (3531099/1048576) (3545765/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6911/2048) (7333/1048576) (by norm_num) hx19
  have hc19 : (-4873054749/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9713587903/10000000000) := cos_encl2 _ (6911/2048) (isub (-4873054749/5000000000) (-9713587903/10000000000) (imul_py (-1945993533/2000000000) (-1216216217/1250000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-16141833/10000000000) (16141833/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1188115981/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-280010809/1250000000) := sin_encl2 _ (6911/2048) (iadd (-1188115981/5000000000) (-280010809/1250000000) (imul_py (-2308187439/10000000000) (-461626199/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68044523/10000000000) (68044523/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-276292867/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1088885727/5000000000) := imul_px (-276292867/1250000000) (-1088885727/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-538911197/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-251111969/5000000000) := imul_px (-538911197/10000000000) (-251111969/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-981697373/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9491714071/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (33387992557/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (34067572533/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp186 rp187 h1 h2
  have hx20 : (449101/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (450995/131072) := imul_nn (449101/131072) (450995/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (879/256) (947/131072) (by norm_num) hx20
  have hc20 : (-9597496049/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-477782439/500000000) := cos_encl2 _ (879/256) (isub (-9597496049/10000000000) (-477782439/500000000) (imul_py (-4788348697/5000000000) (-1915289487/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-4159731/2000000000) (4159731/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2947883887/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-280942477/1000000000) := sin_encl2 _ (879/256) (iadd (-2947883887/10000000000) (-280942477/1000000000) (imul_py (-2878691897/10000000000) (-71965419/250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-6919199/1000000000) (6919199/1000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2121099979/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2087279497/10000000000) := imul_px (-2121099979/10000000000) (-2087279497/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-651498727/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-306837079/5000000000) := imul_px (-651498727/10000000000) (-306837079/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21755047439/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21070707639/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (3273649383/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (267631187/80000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp188 rp189 h1 h2
  have hx21 : (3651217/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3666287/1048576) := imul_nn (3651217/1048576) (3666287/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3573/1024) (7535/1048576) (by norm_num) hx21
  have hc21 : (-4713095189/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9376982151/10000000000) := cos_encl2 _ (3573/1024) (isub (-4713095189/5000000000) (-9376982151/10000000000) (imul_py (-2350426909/2500000000) (-9401464893/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-12241371/5000000000) (12241371/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1737297979/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-3339387851/10000000000) := sin_encl2 _ (3573/1024) (iadd (-1737297979/5000000000) (-3339387851/10000000000) (imul_py (-212939743/625000000) (-3406947921/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6756007/1000000000) (6756007/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1016323459/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-249765967/1250000000) := imul_px (-1016323459/5000000000) (-249765967/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-749255689/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-177896347/2500000000) := imul_px (-749255689/10000000000) (-177896347/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-23787694357/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-184550683/80000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (31987238141/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (32742312987/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp190 rp191 h1 h2
  have hx22 : (926703/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (930577/262144) := imul_nn (926703/262144) (930577/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7255/2048) (1937/262144) (by norm_num) hx22
  have hc22 : (-2308995949/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9178062847/10000000000) := cos_encl2 _ (7255/2048) (isub (-2308995949/2500000000) (-9178062847/10000000000) (imul_py (-2301787249/2500000000) (-9206897647/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-72087/25000000) (72087/25000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3970391463/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1917110209/5000000000) := sin_encl2 _ (7255/2048) (iadd (-3970391463/10000000000) (-1917110209/5000000000) (imul_py (-3902359207/10000000000) (-1951126337/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-265751/39062500) (265751/39062500) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1945487017/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-477520223/2500000000) := imul_px (-1945487017/10000000000) (-477520223/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-418165797/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-99744239/1250000000) := imul_px (-418165797/5000000000) (-99744239/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-12866590687/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24978916267/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (31150906547/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1277774363/400000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp192 rp193 h1 h2
  have hx23 : (3760425/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3776215/1048576) := imul_nn (3760425/1048576) (3776215/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (115/32) (7895/1048576) (by norm_num) hx23
  have hc23 : (-902796223/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8961915533/10000000000) := cos_encl2 _ (115/32) (isub (-902796223/1000000000) (-8961915533/10000000000) (imul_py (-2248766591/2500000000) (-8994811399/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-16447933/5000000000) (16447933/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-88735943/200000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-268826309/625000000) := sin_encl2 _ (115/32) (iadd (-88735943/200000000) (-268826309/625000000) (imul_py (-546133871/1250000000) (-2184473563/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-33863091/5000000000) (33863091/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-929772893/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-911734029/5000000000) := imul_px (-929772893/5000000000) (-911734029/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-91387483/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-218790809/2500000000) := imul_px (-91387483/1000000000) (-218790809/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-689818179/250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-1072095373/400000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (30237031717/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (31069195839/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp194 rp195 h1 h2
  have hx24 : (3811467/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3827573/1048576) := imul_nn (3811467/1048576) (3827573/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1865/512) (8053/1048576) (by norm_num) hx24
  have hc24 : (-2201995687/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4366976049/5000000000) := cos_encl2 _ (1865/512) (isub (-2201995687/2500000000) (-4366976049/5000000000) (imul_py (-8771096757/10000000000) (-8770838089/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-36885991/10000000000) (36885991/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4870262873/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-591924781/1250000000) := sin_encl2 _ (1865/512) (iadd (-4870262873/10000000000) (-591924781/1250000000) (imul_py (-2401450691/5000000000) (-4802759739/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-67361491/10000000000) (67361491/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1775741431/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-347817967/2000000000) := imul_px (-1775741431/10000000000) (-347817967/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-61367113/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-37716181/400000000) := imul_px (-61367113/625000000) (-37716181/400000000) hp24 hs24 (by norm_num)
  have hS24 : (-29368468591/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-356768427/125000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (29255157909/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (15063145657/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp196 rp197 h1 h2
  have hx25 : (482509/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (484531/131072) := imul_nn (482509/131072) (484531/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7555/2048) (1011/131072) (by norm_num) hx25
  have hc25 : (-8579094587/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-531159587/625000000) := cos_encl2 _ (7555/2048) (isub (-8579094587/10000000000) (-531159587/625000000) (imul_py (-8538950997/10000000000) (-4269348491/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-4014359/1000000000) (4014359/1000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-527031519/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-128460827/250000000) := sin_encl2 _ (7555/2048) (iadd (-527031519/1000000000) (-128460827/250000000) (imul_py (-2602225773/5000000000) (-1301074181/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-16465911/2500000000) (16465911/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-338876163/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1657498987/10000000000) := imul_px (-338876163/2000000000) (-1657498987/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1040893169/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-250541099/2500000000) := imul_px (-1040893169/10000000000) (-250541099/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-15531424703/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-30198973147/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (1410713237/500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (14562063459/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp198 rp199 h1 h2
  have hx26 : (3907049/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3923479/1048576) := imul_nn (3907049/1048576) (3923479/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7647/2048) (8215/1048576) (by norm_num) hx26
  have hc26 : (-8340358621/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8252630067/10000000000) := cos_encl2 _ (7647/2048) (isub (-8340358621/10000000000) (-8252630067/10000000000) (imul_py (-8296621653/10000000000) (-1659273407/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-5467121/1250000000) (5467121/1250000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-5647657233/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-2758743613/5000000000) := sin_encl2 _ (7647/2048) (iadd (-5647657233/10000000000) (-2758743613/5000000000) (imul_py (-2791328947/5000000000) (-1116497313/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-64999339/10000000000) (64999339/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-807497339/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-63111851/400000000) := imul_px (-807497339/5000000000) (-63111851/400000000) hp26 hc26 (by norm_num)
  have hi26 : (-1093590431/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-263718073/2500000000) := imul_px (-1093590431/10000000000) (-263718073/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-8169461021/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-15888384711/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (27120674309/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (14034627313/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp200 rp201 h1 h2
  have hx27 : (1976363/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1984469/524288) := imul_nn (1976363/524288) (1984469/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (967/256) (4053/524288) (by norm_num) hx27
  have hc27 : (-4046080793/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-8000116709/10000000000) := cos_encl2 _ (967/256) (isub (-4046080793/5000000000) (-8000116709/10000000000) (imul_py (-50289121/62500000) (-1609203787/2000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-22951113/5000000000) (22951113/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1200004363/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-587544143/1000000000) := sin_encl2 _ (967/256) (iadd (-1200004363/2000000000) (-587544143/1000000000) (imul_py (-1187564067/2000000000) (-593764291/1000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-1555037/250000000) (1555037/250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-153741711/1000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-750242449/5000000000) := imul_px (-153741711/1000000000) (-750242449/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1139934751/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-220397063/2000000000) := imul_px (-1139934751/10000000000) (-220397063/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17107630597/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-415965679/125000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (12990369779/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (26967269311/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp202 rp203 h1 h2
  have hx28 : (3995983/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4012721/1048576) := imul_nn (3995983/1048576) (4012721/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7821/2048) (8369/1048576) (by norm_num) hx28
  have hc28 : (-7842973539/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1548538939/2000000000) := cos_encl2 _ (7821/2048) (isub (-7842973539/10000000000) (-1548538939/2000000000) (imul_py (-7792958223/10000000000) (-7792710011/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-12503829/2500000000) (12503829/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-791095021/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6204164691/10000000000) := sin_encl2 _ (7821/2048) (iadd (-791095021/1250000000) (-6204164691/10000000000) (imul_py (-6266562227/10000000000) (-783295329/1250000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-62197941/10000000000) (62197941/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-146301619/1000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1425630169/10000000000) := imul_px (-146301619/1000000000) (-1425630169/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-590278581/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1142347039/10000000000) := imul_px (-590278581/5000000000) (-1142347039/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-4459784673/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34702884489/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (6200045599/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (807028821/312500000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp204 rp205 h1 h2
  have hx29 : (4038427/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4055269/1048576) := imul_nn (4038427/1048576) (4055269/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (247/64) (8421/1048576) (by norm_num) hx29
  have hc29 : (-948185263/1250000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3739799153/5000000000) := cos_encl2 _ (247/64) (isub (-948185263/1250000000) (-3739799153/5000000000) (imul_py (-7532661661/10000000000) (-7532418749/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-52820443/10000000000) (52820443/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-6637652061/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3258225993/5000000000) := sin_encl2 _ (247/64) (iadd (-6637652061/10000000000) (-3258225993/5000000000) (imul_py (-6577158073/10000000000) (-3288472987/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-15123497/2500000000) (15123497/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1390183449/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-338215863/2500000000) := imul_px (-1390183449/10000000000) (-338215863/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-1216475619/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-589327753/5000000000) := imul_px (-1216475619/10000000000) (-589327753/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-37068460833/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36055747941/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (23583706777/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (12323133383/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp206 rp207 h1 h2
  have hx30 : (1019697/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1023951/262144) := imul_nn (1019697/262144) (1023951/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7983/2048) (2127/262144) (by norm_num) hx30
  have hc30 : (-1832273957/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7217489443/10000000000) := cos_encl2 _ (7983/2048) (isub (-1832273957/2500000000) (-7217489443/10000000000) (imul_py (-7273412347/10000000000) (-1818293231/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-55683481/10000000000) (55683481/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3460887657/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1700879623/2500000000) := sin_encl2 _ (7983/2048) (iadd (-3460887657/5000000000) (-1700879623/2500000000) (imul_py (-428922491/625000000) (-137250679/200000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-29507729/5000000000) (29507729/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1320444313/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-641586413/5000000000) := imul_px (-1320444313/10000000000) (-641586413/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1247059537/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1209574343/10000000000) := imul_px (-1247059537/10000000000) (-1209574343/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-19194452573/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37338920767/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (558416181/250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (23436692423/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp208 rp209 h1 h2
  have hx31 : (2059075/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2067645/524288) := imul_nn (2059075/524288) (2067645/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (2015/512) (4285/524288) (by norm_num) hx31
  have hc31 : (-706859337/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3475895509/5000000000) := cos_encl2 _ (2015/512) (isub (-706859337/1000000000) (-3475895509/5000000000) (imul_py (-7010309263/10000000000) (-56080601/80000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-58284107/10000000000) (58284107/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7188603899/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5526387/7812500) := sin_encl2 _ (2015/512) (iadd (-7188603899/10000000000) (-5526387/7812500) (imul_py (-7131308719/10000000000) (-356553527/500000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-2864759/500000000) (2864759/500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-50105667/400000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-303881489/2500000000) := imul_px (-50105667/400000000) (-303881489/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-159238627/1250000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1236855011/10000000000) := imul_px (-159238627/1250000000) (-1236855011/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-39641546821/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38554446723/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1316421139/625000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (5549959353/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp210 rp211 h1 h2
  have hx32 : (4156487/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4173753/1048576) := imul_nn (4156487/1048576) (4173753/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8135/2048) (8633/1048576) (by norm_num) hx32
  have hc32 : (-340264871/500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6683496103/10000000000) := cos_encl2 _ (8135/2048) (isub (-340264871/500000000) (-6683496103/10000000000) (imul_py (-3372255527/5000000000) (-6744282469/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-30393183/5000000000) (30393183/5000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1859680797/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-7327416887/10000000000) := sin_encl2 _ (8135/2048) (iadd (-1859680797/2500000000) (-7327416887/10000000000) (imul_py (-7383195153/10000000000) (-3691472461/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-11105607/2000000000) (11105607/2000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1186842057/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-57496229/500000000) := imul_px (-1186842057/10000000000) (-57496229/500000000) hp32 hc32 (by norm_num)
  have hi32 : (-648655671/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-39397311/312500000) := imul_px (-648655671/5000000000) (-39397311/312500000) hp32 hs32 (by norm_num)
  have hS32 : (-20414194439/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-39704371303/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (9882713441/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1046956173/500000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp212 rp213 h1 h2
  have hx33 : (4193389/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4210579/1048576) := imul_nn (4193389/1048576) (4210579/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8207/2048) (8595/1048576) (by norm_num) hx33
  have hc33 : (-1635814021/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-256727569/400000000) := cos_encl2 _ (8207/2048) (isub (-1635814021/2500000000) (-256727569/400000000) (imul_py (-3240415757/5000000000) (-1296122759/2000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-6242457/1000000000) (6242457/1000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-1533763621/2000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-3781158851/5000000000) := sin_encl2 _ (8207/2048) (iadd (-1533763621/2000000000) (-3781158851/5000000000) (imul_py (-304627833/400000000) (-3807719991/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-1328057/250000000) (1328057/250000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1123584327/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-217431159/2000000000) := imul_px (-1123584327/10000000000) (-217431159/2000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1316861777/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-51238237/400000000) := imul_px (-1316861777/10000000000) (-51238237/400000000) hp33 hs33 (by norm_num)
  have hS33 : (-8390394641/2000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-20395763549/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (3689713021/2000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (3931633507/2000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp214 rp215 h1 h2
  have hx34 : (2065/512) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4147/1024) := imul_nn (2065/512) (4147/1024) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8277/2048) (17/2048) (by norm_num) hx34
  have hc34 : (-1256362503/2000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1537890747/2500000000) := cos_encl2 _ (8277/2048) (isub (-1256362503/2000000000) (-1537890747/2500000000) (imul_py (-6216794841/10000000000) (-3108290331/5000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-32508837/5000000000) (32508837/5000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7884321659/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-7780843299/10000000000) := sin_encl2 _ (8277/2048) (iadd (-7884321659/10000000000) (-7780843299/10000000000) (imul_py (-1958179351/2500000000) (-3916223777/5000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-10320851/2000000000) (10320851/2000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-212516931/2000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-513157753/5000000000) := imul_px (-212516931/2000000000) (-513157753/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-166706647/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-25962833/200000000) := imul_px (-166706647/1250000000) (-25962833/200000000) hp34 hs34 (by norm_num)
  have hS34 : (-2150727893/500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-10454460651/2500000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (17114911929/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (3672005177/2000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp216 rp217 h1 h2
  have hx35 : (1065961/262144) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (1070359/262144) := imul_nn (1065961/262144) (1070359/262144) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8345/2048) (2199/262144) (by norm_num) hx35
  have hc35 : (-60207453/100000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2942868017/5000000000) := cos_encl2 _ (8345/2048) (isub (-60207453/100000000) (-2942868017/5000000000) (imul_py (-2976672699/5000000000) (-93017749/156250000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-33699951/5000000000) (33699951/5000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1010589883/1250000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-124758701/156250000) := sin_encl2 _ (8345/2048) (iadd (-1010589883/1250000000) (-124758701/156250000) (imul_py (-8034779311/10000000000) (-8034496617/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-49939753/10000000000) (49939753/10000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-1003656481/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-967616649/10000000000) := imul_px (-1003656481/10000000000) (-967616649/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-84232519/625000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-65633169/500000000) := imul_px (-84232519/625000000) (-65633169/500000000) hp35 hs35 (by norm_num)
  have hS35 : (-44018214341/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-42785459253/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (126137533/80000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (3409472501/2000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp218 rp219 h1 h2
  have hx36 : (134297/32768) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (134855/32768) := imul_nn (134297/32768) (134855/32768) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8411/2048) (279/32768) (by norm_num) hx36
  have hc36 : (-360085927/625000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-702643793/1250000000) := cos_encl2 _ (8411/2048) (isub (-360085927/625000000) (-702643793/1250000000) (imul_py (-2845682869/5000000000) (-2845579719/5000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-35004547/5000000000) (35004547/5000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8270888647/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-326946937/400000000) := sin_encl2 _ (8411/2048) (iadd (-8270888647/10000000000) (-326946937/400000000) (imul_py (-4111215029/5000000000) (-4111066007/5000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-48458589/10000000000) (48458589/10000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-946882143/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-910992899/10000000000) := imul_px (-946882143/10000000000) (-910992899/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1359320821/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1324668083/10000000000) := imul_px (-1359320821/10000000000) (-1324668083/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-11241274121/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-5462056519/1250000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (3601967701/2500000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (7861347211/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp220 rp221 h1 h2
  have hx37 : (4330605/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4348819/1048576) := imul_nn (4330605/1048576) (4348819/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2119/512) (9107/1048576) (by norm_num) hx37
  have hc37 : (-687565351/1250000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-107088549/200000000) := cos_encl2 _ (2119/512) (isub (-687565351/1250000000) (-107088549/200000000) (imul_py (-2713788741/5000000000) (-678421597/1250000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-36472663/5000000000) (36472663/5000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8446032063/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4175718527/5000000000) := sin_encl2 _ (2119/512) (iadd (-8446032063/10000000000) (-4175718527/5000000000) (imul_py (-524930809/625000000) (-8398576173/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-47139119/10000000000) (47139119/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-445807913/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-427888149/5000000000) := imul_px (-445807913/5000000000) (-427888149/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-171134093/1250000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1334776119/10000000000) := imul_px (-171134093/1250000000) (-1334776119/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-4585671231/1000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-891044569/200000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (651939903/500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (14387918303/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp222 rp223 h1 h2
  have hx38 : (4362443/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4380469/1048576) := imul_nn (4362443/1048576) (4380469/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4269/1024) (9013/1048576) (by norm_num) hx38
  have hc38 : (-1048887491/2000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-101942071/200000000) := cos_encl2 _ (4269/1024) (isub (-1048887491/2000000000) (-101942071/200000000) (imul_py (-1292716503/2500000000) (-5170674993/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-73571443/10000000000) (73571443/10000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-8603776863/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8514568657/10000000000) := sin_encl2 _ (4269/1024) (iadd (-8603776863/10000000000) (-8514568657/10000000000) (imul_py (-1069916357/1250000000) (-1069876833/1250000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-44446007/10000000000) (44446007/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-419378763/5000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-200922777/2500000000) := imul_px (-419378763/5000000000) (-200922777/2500000000) hp38 hc38 (by norm_num)
  have hi38 : (-688013029/5000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1342543477/10000000000) := imul_px (-688013029/5000000000) (-1342543477/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-11673867459/2500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-22677959779/5000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (5831386001/5000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (6522687413/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp224 rp225 h1 h2
  have hx39 : (4393627/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4411749/1048576) := imul_nn (4393627/1048576) (4411749/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8599/2048) (9061/1048576) (by norm_num) hx39
  have hc39 : (-1247232581/2500000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-2419112297/5000000000) := cos_encl2 _ (8599/2048) (isub (-1247232581/2500000000) (-2419112297/5000000000) (imul_py (-4913669187/10000000000) (-4913485731/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-75261137/10000000000) (75261137/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-4375993449/5000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4333370651/5000000000) := sin_encl2 _ (8599/2048) (iadd (-4375993449/5000000000) (-4333370651/5000000000) (imul_py (-272172709/312500000) (-1088650189/1250000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-4246021/1000000000) (4246021/1000000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-787517953/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-94109423/1250000000) := imul_px (-787517953/10000000000) (-94109423/1250000000) hp39 hc39 (by norm_num)
  have hi39 : (-690763987/5000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-33715757/250000000) := imul_px (-690763987/5000000000) (-33715757/250000000) hp39 hs39 (by norm_num)
  have hS39 : (-47482987789/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-23054397471/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (2570311007/2500000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (5848372273/5000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp226 rp227 h1 h2
  have hx40 : (4424105/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4442711/1048576) := imul_nn (4424105/1048576) (4442711/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8659/2048) (9303/1048576) (by norm_num) hx40
  have hc40 : (-29593439/62500000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1144434227/2500000000) := cos_encl2 _ (8659/2048) (isub (-29593439/62500000) (-1144434227/2500000000) (imul_py (-931287041/2000000000) (-4656251943/10000000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-15703007/2000000000) (15703007/2000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-1778207167/2000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4404031727/5000000000) := sin_encl2 _ (8659/2048) (iadd (-1778207167/2000000000) (-4404031727/5000000000) (imul_py (-553107737/625000000) (-8849375497/10000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-41312043/10000000000) (41312043/10000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-737951559/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-351620621/5000000000) := imul_px (-737951559/10000000000) (-351620621/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1385685893/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-676556299/5000000000) := imul_px (-1385685893/10000000000) (-676556299/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-12055234837/2500000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-5851504523/1250000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1779111627/2000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (2585907987/2500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp228 rp229 h1 h2
  have hx41 : (4453211/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4471973/1048576) := imul_nn (4453211/1048576) (4471973/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (2179/512) (9381/1048576) (by norm_num) hx41
  have hc41 : (-2244329901/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-216393973/500000000) := cos_encl2 _ (2179/512) (isub (-2244329901/5000000000) (-216393973/500000000) (imul_py (-4408357841/10000000000) (-4408181421/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-80301961/10000000000) (80301961/10000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9015316753/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1117009939/1250000000) := sin_encl2 _ (2179/512) (iadd (-9015316753/10000000000) (-1117009939/1250000000) (imul_py (-8975877737/10000000000) (-140242477/156250000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-4929877/1250000000) (4929877/1250000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-345457949/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-328286467/5000000000) := imul_px (-345457949/5000000000) (-328286467/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1387680497/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1355672681/10000000000) := imul_px (-1387680497/10000000000) (-1355672681/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-24455927623/5000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-23734304559/5000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (3753938819/5000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (8987959267/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp230 rp231 h1 h2
  have hx42 : (8755/2048) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (8791/2048) := imul_nn (8755/2048) (8791/2048) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8773/2048) (9/1024) (by norm_num) hx42
  have hc42 : (-4236803107/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-254798007/625000000) := cos_encl2 _ (8773/2048) (isub (-4236803107/10000000000) (-254798007/625000000) (imul_py (-4156865887/10000000000) (-1039176333/2500000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-3996861/500000000) (3996861/500000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-4565807087/5000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-566137061/625000000) := sin_encl2 _ (8773/2048) (iadd (-4565807087/5000000000) (-566137061/625000000) (imul_py (-9095079219/10000000000) (-9094727931/10000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-7306991/2000000000) (7306991/2000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-322138981/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-610955017/10000000000) := imul_px (-322138981/5000000000) (-610955017/10000000000) hp42 hc42 (by norm_num)
  have hi42 : (-55544689/400000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1357484237/10000000000) := imul_px (-55544689/400000000) (-1357484237/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-6194516651/1250000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-9615912827/2000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (6119260413/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (763047503/1000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have e1 := imul_nx (2958020059/1250000000) (24584487959/10000000000) hM hS42 (by norm_num)
  have e2 := imul_nn (6998904097/10000000000) (2190780917/2500000000) hT hI42 (by norm_num)
  have e3 := icmul (-6764918601/2500000000) (-12830055357/5000000000) (((42:ℕ)):ℝ) (by positivity) hr42 (by norm_num)
  have hPR : (720678033/2000000000) ≤ PRe 42 σ t ∧ PRe 42 σ t ≤ (7687500913/10000000000) := iadd (720678033/2000000000) (7687500913/10000000000) (iadd (30663064569/10000000000) (33347611627/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14228030433/2500000000) (-54991001479/10000000000) hT hS42 (by norm_num)
  have f2 := imul_py (-946357743/2500000000) (-752955871/2500000000) hM hI42 (by norm_num)
  have f3 := icmul (-1166438469/200000000) (-28507168977/5000000000) (((42:ℕ)):ℝ) (by positivity) hi42 (by norm_num)
  have hPI : (1557019853/5000000000) ≤ PIm 42 σ t ∧ PIm 42 σ t ≤ (7116352943/10000000000) := isub (1557019853/5000000000) (7116352943/10000000000) (isub (-6737537281/1250000000) (-51205570507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (720678033/2000000000)^2 ≤ PRe 42 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1557019853/5000000000)^2 ≤ PIm 42 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 42 σ t (129/256) (65/128) (147/128) (2551261/16777216) (720678033/2000000000) (1557019853/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp42.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨51, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt232.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt232.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt232.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt232.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4914820929/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (989307881/2000000000) := imul_nn (4914820929/10000000000) (989307881/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (5039240257/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1267711021/2500000000) := imul_nn (5039240257/10000000000) (1267711021/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14914820929/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2989307881/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5039240257/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1267711021/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt233.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt233.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt233.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt233.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (172060529/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2811987/16000000) := imul_nn (172060529/1000000000) (2811987/16000000) hp3 hc3 (by norm_num)
  have hi3 : (5475955293/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5508862431/10000000000) := imul_nn (5475955293/10000000000) (5508862431/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16635426219/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (208800391/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (210303911/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2115941303/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt234.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt234.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt234.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt234.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-138855383/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-837889/80000000) := imul_px (-138855383/10000000000) (-837889/80000000) hp4 hc4 (by norm_num)
  have hi4 : (1988431/4000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4998920307/10000000000) := imul_nn (1988431/4000000) (4998920307/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4124142709/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3319859031/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (309725461/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7789313411/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt235.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt235.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt235.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt235.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-251551707/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-608568819/5000000000) := imul_px (-251551707/2000000000) (-608568819/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4264729819/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (67205877/156250000) := imul_nn (4264729819/10000000000) (67205877/156250000) hp5 hs5 (by norm_num)
  have hS5 : (15238812301/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15382157517/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19751002869/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (397596059/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt236.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt236.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt236.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt236.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1941137577/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-75876751/400000000) := imul_px (-1941137577/10000000000) (-75876751/400000000) hp6 hc6 (by norm_num)
  have hi6 : (3566428577/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3608030871/10000000000) := imul_nn (3566428577/10000000000) (3608030871/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3324418681/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6742619371/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11658715723/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23487833821/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt237.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt237.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt237.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt237.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1178125971/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2311179649/10000000000) := imul_px (-1178125971/5000000000) (-2311179649/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2932939403/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1488499979/5000000000) := imul_nn (2932939403/10000000000) (1488499979/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (5470711391/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11174059093/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26250370849/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26464833779/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt238.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt238.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt238.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt238.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2602390747/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2557637061/10000000000) := imul_px (-2602390747/10000000000) (-2557637061/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2373906199/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2418986739/10000000000) := imul_nn (2373906199/10000000000) (2418986739/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1667806407/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (538526377/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3578034631/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14441910259/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt239.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt239.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt239.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt239.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-27361713/100000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-538475041/2000000000) := imul_px (-27361713/100000000) (-538475041/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (943796249/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (241635787/1250000000) := imul_nn (943796249/5000000000) (241635787/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (1120572147/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5924046827/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15255934773/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15408453407/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt240.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt240.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt240.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt240.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-87372361/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1377239523/5000000000) := imul_px (-87372361/312500000) (-1377239523/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (58572067/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (188546671/1250000000) := imul_nn (58572067/400000000) (188546671/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2806945183/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3169567781/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31976171221/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16162640091/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt241.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt241.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt241.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt241.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-700988399/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1382422361/5000000000) := imul_px (-700988399/2500000000) (-1382422361/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (549138541/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (35658213/312500000) := imul_nn (549138541/5000000000) (35658213/312500000) hp11 hs11 (by norm_num)
  have hS11 : (2991587/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (404723059/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33074448303/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16733171499/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt242.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt242.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt242.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt242.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2777404527/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2740914693/10000000000) := imul_px (-2777404527/10000000000) (-2740914693/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (155914467/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (410325181/5000000000) := imul_nn (155914467/2000000000) (410325181/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-138720647/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1168095817/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16927010319/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (428587417/125000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt243.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt243.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt243.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt243.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-681698241/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2693286653/10000000000) := imul_px (-681698241/2500000000) (-2693286653/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (502080373/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (540087209/10000000000) := imul_nn (502080373/10000000000) (540087209/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-343825369/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5029478287/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34356101011/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34827080569/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt244.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt244.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt244.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt244.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1329899901/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1314490233/5000000000) := imul_px (-1329899901/5000000000) (-1314490233/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (51850443/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (59105373/2000000000) := imul_nn (51850443/2000000000) (59105373/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4080502853/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7658458753/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (17307676613/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (17561303717/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1630379/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1637205/524288) := imul_nn (1630379/524288) (1637205/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3191/1024) (3413/524288) (by norm_num) hx15
  have hc15 : (-9998431133/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-249872877/250000000) := cos_encl2 _ (3191/1024) (isub (-9998431133/10000000000) (-249872877/250000000) (imul_py (-1249597377/1250000000) (-9996567197/10000000000) pt245.1 hd15.1 (by norm_num)) (imul_px (-1652117/10000000000) (1652117/10000000000) pt245.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (188707689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1275467/40000000) := sin_encl2 _ (3191/1024) (iadd (188707689/10000000000) (1275467/40000000) (imul_nn (25378453/1000000000) (253789909/10000000000) pt245.2 hd15.1 (by norm_num)) (imul_nx (-65076841/10000000000) (65076841/10000000000) pt245.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1290792641/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2553519287/10000000000) := imul_px (-1290792641/5000000000) (-2553519287/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (48211387/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (5145693/625000000) := imul_nn (48211387/10000000000) (5145693/625000000) hp15 hs15 (by norm_num)
  have hS15 : (-2685647747/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-255299451/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34663564613/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17602469261/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1669185/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1676223/524288) := imul_nn (1669185/524288) (1676223/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3267/1024) (3519/524288) (by norm_num) hx16
  have hc16 : (-9991353711/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4992287743/5000000000) := cos_encl2 _ (3267/1024) (isub (-9991353711/10000000000) (-4992287743/5000000000) (imul_py (-9988077091/10000000000) (-4993926053/5000000000) pt246.1 hd16.1 (by norm_num)) (imul_nx (-163831/500000000) (163831/500000000) pt246.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-138803951/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-21056283/500000000) := sin_encl2 _ (3267/1024) (iadd (-138803951/2500000000) (-21056283/500000000) (imul_py (-488176231/10000000000) (-488165233/10000000000) pt246.2 hd16.1 (by norm_num)) (imul_nx (-67039573/10000000000) (67039573/10000000000) pt246.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2497839619/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-617313561/2500000000) := imul_px (-2497839619/10000000000) (-617313561/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-69402009/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-52073637/5000000000) := imul_px (-69402009/5000000000) (-52073637/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13240430607/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3170308071/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6904952119/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (2193799453/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1705749/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1712875/524288) := imul_nn (1705749/524288) (1712875/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6677/2048) (3563/524288) (by norm_num) hx17
  have hc17 : (-2484431319/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4960702819/5000000000) := cos_encl2 _ (6677/2048) (isub (-2484431319/2500000000) (-4960702819/5000000000) (imul_py (-4964840053/5000000000) (-1241181351/1250000000) pt247.1 hd17.1 (by norm_num)) (imul_nx (-804517/1000000000) (804517/1000000000) pt247.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-39103461/312500000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1116321519/10000000000) := sin_encl2 _ (6677/2048) (iadd (-39103461/312500000) (-1116321519/10000000000) (imul_py (-236765961/2000000000) (-591901233/5000000000) pt247.2 hd17.1 (by norm_num)) (imul_nx (-67480947/10000000000) (67480947/10000000000) pt247.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-602563463/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2379808657/10000000000) := imul_px (-602563463/2500000000) (-2379808657/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-303487617/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-16735479/625000000) := imul_px (-303487617/10000000000) (-16735479/625000000) hp17 hs17 (by norm_num)
  have hS17 : (-15650684459/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15061040941/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (17110636489/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1088531987/312500000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1740313/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1747431/524288) := imul_nn (1740313/524288) (1747431/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1703/512) (3559/524288) (by norm_num) hx18
  have hc18 : (-393703773/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9817450473/10000000000) := cos_encl2 _ (1703/512) (isub (-393703773/400000000) (-9817450473/10000000000) (imul_py (-2457533911/2500000000) (-4914954577/5000000000) pt248.1 hd18.1 (by norm_num)) (imul_nx (-12458681/10000000000) (12458681/10000000000) pt248.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-475514661/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-442139361/2500000000) := sin_encl2 _ (1703/512) (iadd (-475514661/2500000000) (-442139361/2500000000) (imul_py (-458832297/2500000000) (-18352869/100000000) pt248.2 hd18.1 (by norm_num)) (imul_nx (-4170591/625000000) (4170591/625000000) pt248.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-115996153/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2288014653/10000000000) := imul_px (-115996153/500000000) (-2288014653/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-448319779/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-51521591/1250000000) := imul_px (-448319779/10000000000) (-51521591/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (-17970607519/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8674527797/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33772953199/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4302606357/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3545299/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3560237/1048576) := imul_nn (3545299/1048576) (3560237/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6939/2048) (7469/1048576) (by norm_num) hx19
  have hc19 : (-2428722309/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9679868847/10000000000) := cos_encl2 _ (6939/2048) (isub (-2428722309/2500000000) (-9679868847/10000000000) (imul_py (-303046939/312500000) (-1939451207/2000000000) pt249.1 hd19.1 (by norm_num)) (imul_nx (-4346797/2500000000) (4346797/2500000000) pt249.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2510069721/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2371857307/10000000000) := sin_encl2 _ (6939/2048) (iadd (-2510069721/10000000000) (-2371857307/10000000000) (imul_py (-2440994477/10000000000) (-2440932551/10000000000) pt249.2 hd19.1 (by norm_num)) (imul_nx (-17268811/2500000000) (17268811/2500000000) pt249.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-445749999/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1097658589/5000000000) := imul_px (-445749999/2000000000) (-1097658589/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-17995309/312500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-537918351/10000000000) := imul_px (-17995309/312500000) (-537918351/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-10099678757/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4886093193/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (33197103311/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6776586501/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1803591/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1811129/524288) := imul_nn (1803591/524288) (1811129/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1765/512) (3769/524288) (by norm_num) hx20
  have hc20 : (-9558080087/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9514566453/10000000000) := cos_encl2 _ (1765/512) (isub (-9558080087/10000000000) (-9514566453/10000000000) (imul_py (-9536446479/10000000000) (-9536200061/10000000000) pt250.1 hd20.1 (by norm_num)) (imul_nx (-2704201/1250000000) (2704201/1250000000) pt250.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3077905767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-58814337/200000000) := sin_encl2 _ (1765/512) (iadd (-3077905767/10000000000) (-58814337/200000000) (imul_py (-3009350189/10000000000) (-752318107/2500000000) pt250.2 hd20.1 (by norm_num)) (imul_nx (-34277789/5000000000) (34277789/5000000000) pt250.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-53431327/250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2102769241/10000000000) := imul_px (-53431327/250000000) (-2102769241/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-688241103/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-324956947/5000000000) := imul_px (-688241103/10000000000) (-324956947/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-11168305297/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21647142013/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (126987743/39062500) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (33233018611/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (916487/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (920313/262144) := imul_nn (916487/262144) (920313/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7175/2048) (1913/262144) (by norm_num) hx21
  have hc21 : (-375134177/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1865288323/2000000000) := cos_encl2 _ (7175/2048) (isub (-375134177/400000000) (-1865288323/2000000000) (imul_py (-1870504507/2000000000) (-1870454701/2000000000) pt251.1 hd21.1 (by norm_num)) (imul_nx (-2583189/1000000000) (2583189/1000000000) pt251.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-451008713/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-867868771/2500000000) := sin_encl2 _ (7175/2048) (iadd (-451008713/1250000000) (-867868771/2500000000) (imul_py (-1769909761/5000000000) (-1769862633/5000000000) pt251.2 hd21.1 (by norm_num)) (imul_nx (-34125091/5000000000) (34125091/5000000000) pt251.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1023263007/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-502783623/2500000000) := imul_px (-1023263007/5000000000) (-502783623/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-393672929/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-374290837/5000000000) := imul_px (-393672929/5000000000) (-374290837/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-761973019/312500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-4731655301/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (634430327/200000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (32484436937/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3722307/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3737533/1048576) := imul_nn (3722307/1048576) (3737533/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7285/2048) (7613/1048576) (by norm_num) hx22
  have hc22 : (-143411067/156250000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2279862531/2500000000) := cos_encl2 _ (7285/2048) (isub (-143411067/156250000) (-2279862531/2500000000) (imul_py (-9148999773/10000000000) (-9148758639/10000000000) pt252.1 hd22.1 (by norm_num)) (imul_nx (-5861703/2000000000) (5861703/2000000000) pt252.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-16412923/40000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1985137487/5000000000) := sin_encl2 _ (7285/2048) (iadd (-16412923/40000000) (-1985137487/5000000000) (imul_py (-201840303/500000000) (-252293729/625000000) pt252.2 hd22.1 (by norm_num)) (imul_nx (-6642469/1000000000) (6642469/1000000000) pt252.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1956823287/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1920937401/10000000000) := imul_px (-1956823287/10000000000) (-1920937401/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-174962471/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-52269117/625000000) := imul_px (-174962471/2000000000) (-52269117/625000000) hp22 hs22 (by norm_num)
  have hS22 : (-5267991979/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12789606953/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6169340799/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6329626213/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3775837/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3791523/1048576) := imul_nn (3775837/1048576) (3791523/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3695/1024) (7843/1048576) (by norm_num) hx23
  have hc23 : (-8963764747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4448096267/5000000000) := cos_encl2 _ (3695/1024) (isub (-8963764747/10000000000) (-4448096267/5000000000) (imul_py (-8930103541/10000000000) (-446492687/500000000) pt253.1 hd23.1 (by norm_num)) (imul_nx (-16830603/5000000000) (16830603/5000000000) pt253.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1141788847/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-886688217/2000000000) := sin_encl2 _ (3695/1024) (iadd (-1141788847/2500000000) (-886688217/2000000000) (imul_py (-4500361181/10000000000) (-1125058823/2500000000) pt253.2 hd23.1 (by norm_num)) (imul_nx (-66794207/10000000000) (66794207/10000000000) pt253.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1869075563/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-916200853/5000000000) := imul_px (-1869075563/10000000000) (-916200853/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-59519903/625000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-456591119/5000000000) := imul_px (-59519903/625000000) (-456591119/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-14104517729/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-6852903903/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (29894385547/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (30734948827/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1913525/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1921355/524288) := imul_nn (1913525/524288) (1921355/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3745/1024) (3915/524288) (by norm_num) hx24
  have hc24 : (-8736623349/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2165685151/2500000000) := cos_encl2 _ (3745/1024) (isub (-8736623349/10000000000) (-2165685151/2500000000) (imul_py (-8699803253/10000000000) (-86995607/100000000) pt254.1 hd24.1 (by norm_num)) (imul_nx (-287657/78125000) (287657/78125000) pt254.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4995828143/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4865763111/10000000000) := sin_encl2 _ (3745/1024) (iadd (-4995828143/10000000000) (-4865763111/10000000000) (imul_py (-1232716091/2500000000) (-493072689/1000000000) pt254.2 hd24.1 (by norm_num)) (imul_nx (-64963779/10000000000) (64963779/10000000000) pt254.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-22291961/125000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1746457173/10000000000) := imul_px (-22291961/125000000) (-1746457173/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1019769783/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-980965179/10000000000) := imul_px (-1019769783/10000000000) (-980965179/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14996196169/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-5831614557/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (7218653941/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (929811989/312500000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3875995/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3892069/1048576) := imul_nn (3875995/1048576) (3892069/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3793/1024) (8037/1048576) (by norm_num) hx25
  have hc25 : (-1700014801/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4209036239/5000000000) := cos_encl2 _ (3793/1024) (isub (-1700014801/2000000000) (-4209036239/5000000000) (imul_py (-8459197481/10000000000) (-4229474501/5000000000) pt255.1 hd25.1 (by norm_num)) (imul_nx (-10219131/2500000000) (10219131/2500000000) pt255.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-674742393/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2634054199/5000000000) := sin_encl2 _ (3793/1024) (iadd (-674742393/1250000000) (-2634054199/5000000000) (imul_py (-2666551049/5000000000) (-1333236361/2500000000) pt255.2 hd25.1 (by norm_num)) (imul_nx (-32418523/5000000000) (32418523/5000000000) pt255.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-85000811/500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-831288129/5000000000) := imul_px (-85000811/500000000) (-831288129/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-107958873/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-520227877/5000000000) := imul_px (-107958873/1000000000) (-520227877/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-15846204279/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-30820649043/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (13897513517/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (14356763947/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1961739/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1969909/524288) := imul_nn (1961739/524288) (1969909/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7679/2048) (4085/524288) (by norm_num) hx26
  have hc26 : (-8252885509/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8163632177/10000000000) := cos_encl2 _ (7679/2048) (isub (-8252885509/10000000000) (-8163632177/10000000000) (imul_py (-4104191711/5000000000) (-1026016783/1250000000) pt256.1 hd26.1 (by norm_num)) (imul_nx (-44502087/10000000000) (44502087/10000000000) pt256.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-2887780823/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5647476721/10000000000) := sin_encl2 _ (7679/2048) (iadd (-2887780823/5000000000) (-5647476721/10000000000) (imul_py (-5711605869/10000000000) (-2855716249/5000000000) pt256.2 hd26.1 (by norm_num)) (imul_nx (-63955777/10000000000) (63955777/10000000000) pt256.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-202315639/1250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1580771621/10000000000) := imul_px (-202315639/1250000000) (-1580771621/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-353963/3125000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1093553793/10000000000) := imul_px (-353963/3125000) (-1093553793/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-3331093367/1000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-4050177583/1250000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (13331172717/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (27619974101/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (3968925/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3985507/1048576) := imul_nn (3968925/1048576) (3985507/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (971/256) (8291/1048576) (by norm_num) hx27
  have hc27 : (-1600088129/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7904315767/10000000000) := cos_encl2 _ (971/256) (isub (-1600088129/2000000000) (-7904315767/10000000000) (imul_py (-7952502503/10000000000) (-7952253909/10000000000) pt257.1 hd27.1 (by norm_num)) (imul_nx (-23969071/5000000000) (23969071/5000000000) pt257.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6125692957/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-599974393/1000000000) := sin_encl2 _ (971/256) (iadd (-6125692957/10000000000) (-599974393/1000000000) (imul_py (-1212562641/2000000000) (-3031311841/5000000000) pt257.2 hd27.1 (by norm_num)) (imul_nx (-7859969/1250000000) (7859969/1250000000) pt257.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-769843303/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1501726221/10000000000) := imul_px (-769843303/5000000000) (-1501726221/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1178890991/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1139880167/10000000000) := imul_px (-1178890991/10000000000) (-1139880167/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-8712655069/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-6780629377/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (25483454443/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (13240046967/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (1003093/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1007275/262144) := imul_nn (1003093/262144) (1007275/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7853/2048) (2091/262144) (by norm_num) hx28
  have hc28 : (-7745046459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7642900577/10000000000) := cos_encl2 _ (7853/2048) (isub (-7745046459/10000000000) (-7642900577/10000000000) (imul_py (-7694095903/10000000000) (-7693851133/10000000000) pt258.1 hd28.1 (by norm_num)) (imul_nx (-12737639/2500000000) (12737639/2500000000) pt258.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3224464751/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-632598189/1000000000) := sin_encl2 _ (7853/2048) (iadd (-3224464751/5000000000) (-632598189/1000000000) (imul_py (-6387557299/10000000000) (-6387354093/10000000000) pt258.2 hd28.1 (by norm_num)) (imul_nx (-61372203/10000000000) (61372203/10000000000) pt258.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1463677217/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1425692609/10000000000) := imul_px (-1463677217/10000000000) (-1425692609/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-609366983/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-59001851/500000000) := imul_px (-609366983/5000000000) (-59001851/500000000) hp28 hs28 (by norm_num)
  have hS28 : (-36314297493/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17664419747/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (24264720477/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (12650028457/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (2027467/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2035765/524288) := imul_nn (2027467/524288) (2035765/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (31/8) (4149/524288) (by norm_num) hx29
  have hc29 : (-3740976101/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7375771681/10000000000) := cos_encl2 _ (31/8) (isub (-3740976101/5000000000) (-7375771681/10000000000) (imul_py (-1857244563/2500000000) (-7428745631/10000000000) pt259.1 hd29.1 (by norm_num)) (imul_nx (-1059479/200000000) (1059479/200000000) pt259.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1688209537/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6635048769/10000000000) := sin_encl2 _ (31/8) (iadd (-1688209537/2500000000) (-6635048769/10000000000) (imul_py (-6694048263/10000000000) (-3346919327/5000000000) pt259.2 hd29.1 (by norm_num)) (imul_nx (-11757977/2000000000) (11757977/2000000000) pt259.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1389364627/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-675873919/5000000000) := imul_px (-1389364627/10000000000) (-675873919/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-25079429/200000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-607998269/5000000000) := imul_px (-25079429/200000000) (-607998269/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-942591553/250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-9170146833/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (23010749027/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (3010507547/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4095803/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4112581/1048576) := imul_nn (4095803/1048576) (4112581/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (501/128) (8389/1048576) (by norm_num) hx30
  have hc30 : (-1443545291/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3552913517/5000000000) := cos_encl2 _ (501/128) (isub (-1443545291/2000000000) (-3552913517/5000000000) (imul_py (-3580945673/5000000000) (-7161662143/10000000000) pt260.1 hd30.1 (by norm_num)) (imul_nx (-55835109/10000000000) (55835109/10000000000) pt260.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1759090059/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3460770633/5000000000) := sin_encl2 _ (501/128) (iadd (-1759090059/2500000000) (-3460770633/5000000000) (imul_py (-6979062427/10000000000) (-279153563/400000000) pt260.2 hd30.1 (by norm_num)) (imul_nx (-57297809/10000000000) (57297809/10000000000) pt260.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-263554317/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1280217041/10000000000) := imul_px (-263554317/2000000000) (-1280217041/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1284658769/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-623507653/5000000000) := imul_px (-1284658769/10000000000) (-623507653/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-7804286741/2000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37960804373/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (10863045129/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (2283704507/1000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4135063/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4152169/1048576) := imul_nn (4135063/1048576) (4152169/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8093/2048) (8553/1048576) (by norm_num) hx31
  have hc31 : (-6953577683/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3417591881/5000000000) := cos_encl2 _ (8093/2048) (isub (-6953577683/10000000000) (-3417591881/5000000000) (imul_py (-6894495401/10000000000) (-1723566511/2500000000) pt261.1 hd31.1 (by norm_num)) (imul_nx (-29541141/5000000000) (29541141/5000000000) pt261.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1459914803/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7186859337/10000000000) := sin_encl2 _ (8093/2048) (iadd (-1459914803/2000000000) (-7186859337/10000000000) (imul_py (-7243337157/10000000000) (-1448619239/2000000000) pt261.2 hd31.1 (by norm_num)) (imul_nx (-28118429/5000000000) (28118429/5000000000) pt261.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1248900271/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-151409573/1250000000) := imul_px (-1248900271/10000000000) (-151409573/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-1311043089/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-318399429/2500000000) := imul_px (-1311043089/10000000000) (-318399429/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-5033791747/1250000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-39172080957/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (20415047169/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (10781723677/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (2086737/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2095279/524288) := imul_nn (2086737/524288) (2095279/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (1021/256) (4271/524288) (by norm_num) hx32
  have hc32 : (-1671424059/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6563430259/10000000000) := cos_encl2 _ (1021/256) (isub (-1671424059/2500000000) (-6563430259/10000000000) (imul_py (-1324934631/2000000000) (-331222667/500000000) pt262.1 hd32.1 (by norm_num)) (imul_nx (-61023081/10000000000) (61023081/10000000000) pt262.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7544874679/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1859173289/2500000000) := sin_encl2 _ (1021/256) (iadd (-7544874679/10000000000) (-1859173289/2500000000) (imul_py (-1872727049/2500000000) (-7490659639/10000000000) pt262.2 hd32.1 (by norm_num)) (imul_nx (-53966483/10000000000) (53966483/10000000000) pt262.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1181876163/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-286164633/2500000000) := imul_px (-1181876163/10000000000) (-286164633/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-666879501/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-81059693/625000000) := imul_px (-666879501/5000000000) (-81059693/625000000) hp32 hs32 (by norm_num)
  have hS32 : (-41452210139/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40316739489/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (19081288167/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (10133246133/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (2105289/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2114103/524288) := imul_nn (2105289/524288) (2114103/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8241/2048) (4407/524288) (by norm_num) hx33
  have hc33 : (-320921123/500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-6288376673/10000000000) := cos_encl2 _ (8241/2048) (isub (-320921123/500000000) (-6288376673/10000000000) (imul_py (-1270702359/2000000000) (-3176643669/5000000000) pt263.1 hd33.1 (by norm_num)) (imul_nx (-12982133/2000000000) (12982133/2000000000) pt263.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-777563897/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1533710983/2000000000) := sin_encl2 _ (8241/2048) (iadd (-777563897/1000000000) (-1533710983/2000000000) (imul_py (-1930558337/2500000000) (-7721960537/10000000000) pt263.2 hd33.1 (by norm_num)) (imul_nx (-26702811/5000000000) (26702811/5000000000) pt263.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1117304919/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-1079815479/10000000000) := imul_px (-1117304919/10000000000) (-1079815479/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-270713239/2000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-164601787/1250000000) := imul_px (-270713239/2000000000) (-164601787/1250000000) hp33 hs33 (by norm_num)
  have hS33 : (-21284757529/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-5174569371/1250000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (4431930493/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1894967797/1000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4246527/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4263937/1048576) := imul_nn (4246527/1048576) (4263937/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8311/2048) (8705/1048576) (by norm_num) hx34
  have hc34 : (-6151781729/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-6019826103/10000000000) := cos_encl2 _ (8311/2048) (isub (-6151781729/10000000000) (-6019826103/10000000000) (imul_py (-243436351/400000000) (-6085699057/10000000000) pt264.1 hd34.1 (by norm_num)) (imul_nx (-32936477/5000000000) (32936477/5000000000) pt264.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7985365403/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-246376399/312500000) := sin_encl2 _ (8311/2048) (iadd (-7985365403/10000000000) (-246376399/312500000) (imul_py (-7934841801/10000000000) (-793456837/1000000000) pt264.2 hd34.1 (by norm_num)) (imul_nx (-25261801/5000000000) (25261801/5000000000) pt264.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-1055022667/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-1018267189/10000000000) := imul_px (-1055022667/10000000000) (-1018267189/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1369479913/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1333603989/10000000000) := imul_px (-1369479913/10000000000) (-1333603989/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-1744981509/400000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-42414822157/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (16358242059/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (17616073981/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4281185/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4298911/1048576) := imul_nn (4281185/1048576) (4298911/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8379/2048) (8863/1048576) (by norm_num) hx35
  have hc35 : (-735985067/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5750194087/10000000000) := cos_encl2 _ (8379/2048) (isub (-735985067/1250000000) (-5750194087/10000000000) (imul_py (-5819141247/10000000000) (-45460417/78125000) pt265.1 hd35.1 (by norm_num)) (imul_nx (-68739289/10000000000) (68739289/10000000000) pt265.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-63919439/78125000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2020756521/2500000000) := sin_encl2 _ (8379/2048) (iadd (-63919439/78125000) (-2020756521/2500000000) (imul_py (-1016562799/1250000000) (-2033052971/2500000000) pt265.2 hd35.1 (by norm_num)) (imul_nx (-245929/50000000) (245929/50000000) pt265.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-995234477/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-479276979/5000000000) := imul_px (-995234477/10000000000) (-479276979/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1382959133/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-53897427/400000000) := imul_px (-1382959133/10000000000) (-53897427/400000000) hp35 hs35 (by norm_num)
  have hS35 : (-22309886101/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-8674675223/2000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (7487641463/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (8134319153/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4315359/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4333345/1048576) := imul_nn (4315359/1048576) (4333345/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4223/1024) (8993/1048576) (by norm_num) hx36
  have hc36 : (-5621364069/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-1095694937/2000000000) := cos_encl2 _ (4223/1024) (isub (-5621364069/10000000000) (-1095694937/2000000000) (imul_py (-1110004287/2000000000) (-5549817319/10000000000) pt266.1 hd36.1 (by norm_num)) (imul_nx (-35671317/5000000000) (35671317/5000000000) pt266.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8366088337/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-1033823009/1250000000) := sin_encl2 _ (4223/1024) (iadd (-8366088337/10000000000) (-1033823009/1250000000) (imul_py (-8318489171/10000000000) (-4159091619/5000000000) pt266.2 hd36.1 (by norm_num)) (imul_nx (-23799583/5000000000) (23799583/5000000000) pt266.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-468447397/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-900385861/10000000000) := imul_px (-468447397/5000000000) (-900385861/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-69717461/500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-679634149/5000000000) := imul_px (-69717461/500000000) (-679634149/5000000000) hp36 hs36 (by norm_num)
  have hS36 : (-11389166749/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-5534220247/1250000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (6790466853/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1863671251/1250000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4348137/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4366103/1048576) := imul_nn (4348137/1048576) (4366103/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4255/1024) (8983/1048576) (by norm_num) hx37
  have hc37 : (-5360115293/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2607246547/5000000000) := cos_encl2 _ (4255/1024) (isub (-5360115293/10000000000) (-2607246547/5000000000) (imul_py (-2643700603/5000000000) (-5287207181/10000000000) pt267.1 hd37.1 (by norm_num)) (imul_nx (-72714087/10000000000) (72714087/10000000000) pt267.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-1066641761/1250000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8442229807/10000000000) := sin_encl2 _ (4255/1024) (iadd (-1066641761/1250000000) (-8442229807/10000000000) (imul_py (-8487837681/10000000000) (-4243763107/5000000000) pt267.2 hd37.1 (by norm_num)) (imul_nx (-45296407/10000000000) (45296407/10000000000) pt267.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-881198383/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-422624919/5000000000) := imul_px (-881198383/10000000000) (-422624919/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-701419983/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-684226947/5000000000) := imul_px (-701419983/5000000000) (-684226947/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-46437865379/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-22559505907/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (608904687/500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (6770458057/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4380403/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4398349/1048576) := imul_nn (4380403/1048576) (4398349/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8573/2048) (8973/1048576) (by norm_num) hx38
  have hc38 : (-5097830817/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-4949666069/10000000000) := cos_encl2 _ (8573/2048) (isub (-5097830817/10000000000) (-4949666069/10000000000) (imul_py (-1004768083/2000000000) (-5023656471/10000000000) pt268.1 hd38.1 (by norm_num)) (imul_nx (-36995201/5000000000) (36995201/5000000000) pt268.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-1737887311/2000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2150784689/2500000000) := sin_encl2 _ (8573/2048) (iadd (-1737887311/2000000000) (-2150784689/2500000000) (imul_py (-4323222973/5000000000) (-1729225873/2000000000) pt268.2 hd38.1 (by norm_num)) (imul_nx (-42990609/10000000000) (42990609/10000000000) pt268.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-413489011/5000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-791612439/10000000000) := imul_px (-413489011/5000000000) (-791612439/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-11276911/80000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-687960719/5000000000) := imul_px (-11276911/80000000) (-687960719/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-47264843401/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-45910624253/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (2153695973/2000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (3041248669/2500000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (1102865/262144) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (1107439/262144) := imul_nn (1102865/262144) (1107439/262144) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4317/1024) (2287/262144) (by norm_num) hx39
  have hc39 : (-4840819687/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4687227907/10000000000) := cos_encl2 _ (4317/1024) (isub (-4840819687/10000000000) (-4687227907/10000000000) (imul_py (-4764114449/10000000000) (-952786629/2000000000) pt269.1 hd39.1 (by norm_num)) (imul_nx (-38352619/5000000000) (38352619/5000000000) pt269.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-4416893877/5000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-437516343/500000000) := sin_encl2 _ (4317/1024) (iadd (-4416893877/5000000000) (-437516343/500000000) (imul_py (-4396112303/5000000000) (-1098986251/1250000000) pt269.2 hd39.1 (by norm_num)) (imul_nx (-10390787/2500000000) (10390787/2500000000) pt269.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-155030441/2000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-739891903/10000000000) := imul_px (-155030441/2000000000) (-739891903/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-88408711/625000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1381263323/10000000000) := imul_px (-88408711/625000000) (-1381263323/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-24019997803/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-11662629039/2500000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (9353940489/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (10783731353/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4442237/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4460419/1048576) := imul_nn (4442237/1048576) (4460419/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4347/1024) (9091/1048576) (by norm_num) hx40
  have hc40 : (-4581926697/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4426948409/10000000000) := cos_encl2 _ (4347/1024) (isub (-4581926697/10000000000) (-4426948409/10000000000) (imul_py (-4504522201/10000000000) (-900870581/2000000000) pt270.1 hd40.1 (by norm_num)) (imul_nx (-4837781/625000000) (4837781/625000000) pt270.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-896705891/1000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-555538517/625000000) := sin_encl2 _ (4347/1024) (iadd (-896705891/1000000000) (-555538517/625000000) (imul_py (-8928005363/10000000000) (-8927669819/10000000000) pt270.2 hd40.1 (by norm_num)) (imul_nx (-39053547/10000000000) (39053547/10000000000) pt270.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-45279177/625000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-689947531/10000000000) := imul_px (-45279177/625000000) (-689947531/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1417817697/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-27706123/200000000) := imul_px (-1417817697/10000000000) (-27706123/200000000) hp40 hs40 (by norm_num)
  have hS40 : (-24382231219/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-47340463687/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (992015349/1250000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (9398425203/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (2235911/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2245113/524288) := imul_nn (2235911/524288) (2245113/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (547/128) (4601/524288) (by norm_num) hx41
  have hc41 : (-2164671677/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4170304621/10000000000) := cos_encl2 _ (547/128) (isub (-2164671677/5000000000) (-4170304621/10000000000) (imul_py (-4249905813/10000000000) (-2124871081/5000000000) pt271.1 hd41.1 (by norm_num)) (imul_nx (-79437541/10000000000) (79437541/10000000000) pt271.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9089273663/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-9014333209/10000000000) := sin_encl2 _ (547/128) (iadd (-9089273663/10000000000) (-9014333209/10000000000) (imul_py (-9051977717/10000000000) (-1810325831/2000000000) pt271.2 hd41.1 (by norm_num)) (imul_nx (-18647973/5000000000) (18647973/5000000000) pt271.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-676130371/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-160477977/2500000000) := imul_px (-676130371/10000000000) (-160477977/2500000000) hp41 hc41 (by norm_num)
  have hi41 : (-1419507179/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-693763209/5000000000) := imul_px (-1419507179/10000000000) (-693763209/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-49440592809/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-9596475119/2000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (6516615613/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (1602179757/2000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4500991/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4519425/1048576) := imul_nn (4500991/1048576) (4519425/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8809/2048) (9217/1048576) (by norm_num) hx42
  have hc42 : (-2038466639/5000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-122363353/312500000) := cos_encl2 _ (8809/2048) (isub (-2038466639/5000000000) (-122363353/312500000) (imul_py (-1998178741/5000000000) (-999050773/2500000000) pt272.1 hd42.1 (by norm_num)) (imul_nx (-20143949/2500000000) (20143949/2500000000) pt272.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9201868301/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4565629037/5000000000) := sin_encl2 _ (8809/2048) (iadd (-9201868301/10000000000) (-4565629037/5000000000) (imul_py (-4583370127/5000000000) (-9166386121/10000000000) pt272.2 hd42.1 (by norm_num)) (imul_nx (-35128047/10000000000) (35128047/10000000000) pt272.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-314542519/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-595436551/10000000000) := imul_px (-314542519/5000000000) (-595436551/10000000000) hp42 hc42 (by norm_num)
  have hi42 : (-354970101/2500000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1388560351/10000000000) := imul_px (-354970101/2500000000) (-1388560351/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-50069677847/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-24288906073/5000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (5096735209/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (3311169217/5000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (4528921/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4547815/1048576) := imul_nn (4528921/1048576) (4547815/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (277/64) (9447/1048576) (by norm_num) hx43
  have hc43 : (-3832292433/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-366509329/1000000000) := cos_encl2 _ (277/64) (isub (-3832292433/10000000000) (-366509329/1000000000) (imul_py (-3748768933/10000000000) (-374861679/1000000000) pt273.1 hd43.1 (by norm_num)) (imul_nx (-167047/20000000) (167047/20000000) pt273.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-465226001/500000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-288643617/312500000) := sin_encl2 _ (277/64) (iadd (-465226001/500000000) (-288643617/312500000) (imul_py (-4635373003/5000000000) (-4635184879/5000000000) pt273.2 hd43.1 (by norm_num)) (imul_nx (-16887007/5000000000) (16887007/5000000000) pt273.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-584419699/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-550769243/10000000000) := imul_px (-584419699/10000000000) (-550769243/10000000000) hp43 hc43 (by norm_num)
  have hi43 : (-1418927413/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-173502843/1250000000) := imul_px (-1418927413/10000000000) (-173502843/1250000000) hp43 hs43 (by norm_num)
  have hS43 : (-25327048773/5000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-49128581389/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (919451949/2500000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (523431569/1000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (4557011/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4576045/1048576) := imul_nn (4557011/1048576) (4576045/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (8919/2048) (9517/1048576) (by norm_num) hx44
  have hc44 : (-3583502551/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-34133071/100000000) := cos_encl2 _ (8919/2048) (isub (-3583502551/10000000000) (-34133071/100000000) (imul_py (-1749238437/5000000000) (-3498332777/10000000000) pt274.1 hd44.1 (by norm_num)) (imul_nx (-85025677/10000000000) (85025677/10000000000) pt274.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9399818537/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4667963751/5000000000) := sin_encl2 _ (8919/2048) (iadd (-9399818537/10000000000) (-4667963751/5000000000) (imul_py (-4684032973/5000000000) (-9367680093/10000000000) pt274.2 hd44.1 (by norm_num)) (imul_nx (-31752591/10000000000) (31752591/10000000000) pt274.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-135058469/2500000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-507024301/10000000000) := imul_px (-135058469/2500000000) (-507024301/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1417077377/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-86674411/625000000) := imul_px (-1417077377/10000000000) (-86674411/625000000) hp44 hs44 (by norm_num)
  have hS44 : (-25597165711/5000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-4963560569/1000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (2260730419/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (1923762557/5000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (2292037/524288) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (2301627/524288) := imul_nn (2292037/524288) (2301627/524288) hT hL45 (by norm_num)
  have hd45 := dtrig _ (2243/512) (4795/524288) (by norm_num) hx45
  have hc45 : (-417671789/1250000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-633656793/2000000000) := cos_encl2 _ (2243/512) (isub (-417671789/1250000000) (-633656793/2000000000) (imul_py (-3254897203/10000000000) (-1627380537/5000000000) pt275.1 hd45.1 (by norm_num)) (imul_nx (-86477109/10000000000) (86477109/10000000000) pt275.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-296413257/312500000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-2356322977/2500000000) := sin_encl2 _ (2243/512) (iadd (-296413257/312500000) (-2356322977/2500000000) (imul_py (-9455455791/10000000000) (-9455060341/10000000000) pt275.2 hd45.1 (by norm_num)) (imul_nx (-29768433/10000000000) (29768433/10000000000) pt275.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-498103133/10000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-232664187/5000000000) := imul_px (-498103133/10000000000) (-232664187/5000000000) hp45 hc45 (by norm_num)
  have hi45 : (-706987523/5000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-692150043/5000000000) := imul_px (-706987523/5000000000) (-692150043/5000000000) hp45 hs45 (by norm_num)
  have hS45 : (-10338486911/2000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-3131308379/625000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (846755373/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (615806257/2500000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4610191/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4629361/1048576) := imul_nn (4610191/1048576) (4629361/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9023/2048) (9585/1048576) (by norm_num) hx46
  have hc46 : (-155279771/500000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1465588591/5000000000) := cos_encl2 _ (9023/2048) (isub (-155279771/500000000) (-1465588591/5000000000) (imul_py (-603689871/2000000000) (-3018323247/10000000000) pt276.1 hd46.1 (by norm_num)) (imul_nx (-17429213/2000000000) (17429213/2000000000) pt276.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-4780580947/5000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9505580493/10000000000) := sin_encl2 _ (9023/2048) (iadd (-4780580947/5000000000) (-9505580493/10000000000) (imul_py (-1191696293/1250000000) (-9533172043/10000000000) pt276.2 hd46.1 (by norm_num)) (imul_nx (-551831/200000000) (551831/200000000) pt276.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-457895519/10000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-106440659/2500000000) := imul_px (-457895519/10000000000) (-106440659/2500000000) hp46 hc46 (by norm_num)
  have hi46 : (-352429453/2500000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1380715241/10000000000) := imul_px (-352429453/2500000000) (-1380715241/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-26075165037/5000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-505266967/100000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-562962439/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (1082509787/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (4636411/1048576) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (4655365/1048576) := imul_nn (4636411/1048576) (4655365/1048576) hT hL47 (by norm_num)
  have hd47 := dtrig _ (4537/1024) (9477/1048576) (by norm_num) hx47
  have hc47 : (-2866946489/10000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-269319953/1000000000) := cos_encl2 _ (4537/1024) (isub (-2866946489/10000000000) (-269319953/1000000000) (imul_py (-347516223/1250000000) (-556003247/2000000000) pt277.1 hd47.1 (by norm_num)) (imul_nx (-17363341/2000000000) (17363341/2000000000) pt277.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-1926179983/2000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-4790127061/5000000000) := sin_encl2 _ (4537/1024) (iadd (-1926179983/2000000000) (-4790127061/5000000000) (imul_py (-9605773181/10000000000) (-1200672607/1250000000) pt277.2 hd47.1 (by norm_num)) (imul_nx (-12563367/5000000000) (12563367/5000000000) pt277.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-209093779/5000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-386979071/10000000000) := imul_px (-209093779/5000000000) (-386979071/10000000000) hp47 hc47 (by norm_num)
  have hi47 : (-351203147/2500000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-344140659/2500000000) := imul_px (-351203147/2500000000) (-344140659/2500000000) hp47 hs47 (by norm_num)
  have hS47 : (-51336443/9765625) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-50913675771/10000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-1967775027/10000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-294052849/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (4661793/1048576) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (4681183/1048576) := imul_nn (4661793/1048576) (4681183/1048576) hT hL48 (by norm_num)
  have hd48 := dtrig _ (2281/512) (9695/1048576) (by norm_num) hx48
  have hc48 : (-2634223413/10000000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-98211403/400000000) := cos_encl2 _ (2281/512) (isub (-2634223413/10000000000) (-98211403/400000000) (imul_py (-2544808631/10000000000) (-2544699857/10000000000) pt278.1 hd48.1 (by norm_num)) (imul_nx (-44707391/5000000000) (44707391/5000000000) pt278.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-2423576769/2500000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-4823417881/5000000000) := sin_encl2 _ (2281/512) (iadd (-2423576769/2500000000) (-4823417881/5000000000) (imul_py (-9670778099/10000000000) (-9670364739/10000000000) pt278.2 hd48.1 (by norm_num)) (imul_nx (-23528977/10000000000) (23528977/10000000000) pt278.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-76043557/2000000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-69814167/2000000000) := imul_px (-76043557/2000000000) (-69814167/2000000000) hp48 hc48 (by norm_num)
  have hi48 : (-34981353/250000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-274300451/2000000000) := imul_px (-34981353/250000000) (-274300451/2000000000) hp48 hs48 (by norm_num)
  have hS48 : (-52948735417/10000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-25631373303/5000000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-3367029147/10000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-52048597/312500000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (4686375/1048576) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (4705753/1048576) := imul_nn (4686375/1048576) (4705753/1048576) hT hL49 (by norm_num)
  have hd49 := dtrig _ (2293/512) (9689/1048576) (by norm_num) hx49
  have hc49 : (-601839393/2500000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-2227486693/10000000000) := cos_encl2 _ (2293/512) (isub (-601839393/2500000000) (-2227486693/10000000000) (imul_py (-5793679/25000000) (-463474533/2000000000) pt279.1 hd49.1 (by norm_num)) (imul_nx (-22471493/2500000000) (22471493/2500000000) pt279.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-9749174341/10000000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-4852965743/5000000000) := sin_encl2 _ (2293/512) (iadd (-9749174341/10000000000) (-4852965743/5000000000) (imul_py (-4863880277/5000000000) (-9727345273/10000000000) pt279.2 hd49.1 (by norm_num)) (imul_nx (-21413787/10000000000) (21413787/10000000000) pt279.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-68781727/2000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-19588191/625000000) := imul_px (-68781727/2000000000) (-19588191/625000000) hp49 hc49 (by norm_num)
  have hi49 : (-348185213/2500000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-136564059/1000000000) := imul_px (-348185213/2500000000) (-136564059/1000000000) hp49 hs49 (by norm_num)
  have hS49 : (-13323161013/2500000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-25788078831/5000000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-4759769999/10000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-1515597847/5000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (4710951/1048576) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (4730329/1048576) := imul_nn (4710951/1048576) (4730329/1048576) hT hL50 (by norm_num)
  have hd50 := dtrig _ (2305/512) (9689/1048576) (by norm_num) hx50
  have hc50 : (-87168989/400000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-999204651/5000000000) := cos_encl2 _ (2305/512) (isub (-87168989/400000000) (-999204651/5000000000) (imul_py (-2088861601/10000000000) (-1044386213/5000000000) pt280.1 hd50.1 (by norm_num)) (imul_nx (-22590781/2500000000) (22590781/2500000000) pt280.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-9798701031/10000000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-9759680753/10000000000) := sin_encl2 _ (2305/512) (iadd (-9798701031/10000000000) (-9759680753/10000000000) (imul_py (-1955879927/2000000000) (-9778982149/10000000000) pt280.2 hd50.1 (by norm_num)) (imul_nx (-4825349/2500000000) (4825349/2500000000) pt280.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-308189223/10000000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-139165731/5000000000) := imul_px (-308189223/10000000000) (-139165731/5000000000) hp50 hc50 (by norm_num)
  have hi50 : (-173218371/1250000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-67964711/500000000) := imul_px (-173218371/1250000000) (-67964711/500000000) hp50 hs50 (by norm_num)
  have hS50 : (-2144033331/400000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-12963622281/2500000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-6145516967/10000000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-2195244957/5000000000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (2367399/524288) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (2377305/524288) := imul_nn (2367399/524288) (2377305/524288) hT hL51 (by norm_num)
  have hd51 := dtrig _ (9267/2048) (4953/524288) (by norm_num) hx51
  have hc51 : (-978358563/5000000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-35420061/200000000) := cos_encl2 _ (9267/2048) (isub (-978358563/5000000000) (-35420061/200000000) (imul_py (-465975419/2500000000) (-3727637/20000000) pt281.1 hd51.1 (by norm_num)) (imul_nx (-1856309/200000000) (1856309/200000000) pt281.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-4921183251/5000000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-4903355579/5000000000) := sin_encl2 _ (9267/2048) (iadd (-4921183251/5000000000) (-4903355579/5000000000) (imul_py (-245618951/250000000) (-491215981/500000000) pt281.2 hd51.1 (by norm_num)) (imul_nx (-8804231/5000000000) (8804231/5000000000) pt281.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-17124721/625000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-7631563/312500000) := imul_px (-17124721/625000000) (-7631563/312500000) hp51 hc51 (by norm_num)
  have hi51 : (-86138041/625000000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-1352282873/10000000000) := imul_px (-86138041/625000000) (-1352282873/10000000000) hp51 hs51 (by norm_num)
  have hS51 : (-53874828811/10000000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-2604934957/500000000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-7523725623/10000000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-5742772787/10000000000) := SI_step 50 hI50 hi51 (by norm_num)
  have e1 := imul_nx (12922919513/5000000000) (13468707203/5000000000) hM hS51 (by norm_num)
  have e2 := imul_px (-867579611/1000000000) (-3297607811/5000000000) hT hI51 (by norm_num)
  have e3 := icmul (-873360771/625000000) (-389209713/312500000) (((51:ℕ)):ℝ) (by positivity) hr51 (by norm_num)
  have hPR : (159813529/500000000) ≤ PRe 51 σ t ∧ PRe 51 σ t ≤ (246483999/312500000) := iadd (159813529/500000000) (246483999/312500000) (iadd (4292510729/2500000000) (39730857/19531250) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-62124411973/10000000000) (-59832099793/10000000000) hT hS51 (by norm_num)
  have f2 := imul_nx (2848953687/10000000000) (940465703/2500000000) hM hI51 (by norm_num)
  have f3 := icmul (-4393040091/625000000) (-68966426523/10000000000) (((51:ℕ)):ℝ) (by positivity) hi51 (by norm_num)
  have hPI : (1540075869/5000000000) ≤ PIm 51 σ t ∧ PIm 51 σ t ≤ (950948497/1250000000) := isub (1540075869/5000000000) (950948497/1250000000) (isub (-13177254957/2000000000) (-1567026337/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (159813529/500000000)^2 ≤ PRe 51 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1540075869/5000000000)^2 ≤ PIm 51 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 51 σ t (1/2) (129/256) (369/320) (2349283/16777216) (159813529/500000000) (1540075869/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp51.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨42, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp150 rp151 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt232.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt232.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt232.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt232.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1225382873/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4933164099/10000000000) := imul_nn (1225382873/2500000000) (4933164099/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1005122879/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5057132661/10000000000) := imul_nn (1005122879/2000000000) (5057132661/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3725382873/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14933164099/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1005122879/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5057132661/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp152 rp153 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt233.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt233.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt233.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt233.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (53538667/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (54686429/312500000) := imul_nn (53538667/312500000) (54686429/312500000) hp3 hc3 (by norm_num)
  have hi3 : (1363126563/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5485271707/10000000000) := imul_nn (1363126563/2500000000) (5485271707/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4153692209/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16683129827/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10478120647/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (658900273/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp154 rp155 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt234.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt234.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt234.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt234.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-138105489/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-52085249/5000000000) := imul_px (-138105489/10000000000) (-52085249/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4944231197/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1242980863/2500000000) := imul_nn (4944231197/10000000000) (1242980863/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (16476663347/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16578959329/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3855587961/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (775716391/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp156 rp157 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt235.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt235.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt235.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt235.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-31246897/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-120950977/1000000000) := imul_px (-31246897/250000000) (-120950977/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (2119001261/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (427421969/1000000000) := imul_nn (2119001261/5000000000) (427421969/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (15226787467/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15369449559/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9830177183/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1978854751/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp158 rp159 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt236.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt236.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt236.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt236.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-19275989/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-376737689/2000000000) := imul_px (-19275989/100000000) (-376737689/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1770777007/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3582866263/10000000000) := imul_nn (1770777007/5000000000) (3582866263/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13299188567/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6742880557/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1160095419/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23371413773/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp160 rp161 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt237.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt237.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt237.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt237.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2338409481/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1146839311/5000000000) := imul_px (-2338409481/10000000000) (-1146839311/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2910730203/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (59089139/200000000) := imul_nn (2910730203/10000000000) (59089139/200000000) hp7 hs7 (by norm_num)
  have hS7 : (5480389543/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2798020623/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26112638583/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26325870723/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp162 rp163 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt238.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt238.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt238.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt238.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-645334461/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-253694567/1000000000) := imul_px (-645334461/2500000000) (-253694567/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (1177350599/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (299927193/1250000000) := imul_nn (1177350599/5000000000) (299927193/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (4189720621/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4327568411/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28467339781/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28725288267/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp164 rp165 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt239.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt239.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt239.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt239.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2712787353/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-83417681/312500000) := imul_px (-2712787353/10000000000) (-83417681/312500000) hp9 hc9 (by norm_num)
  have hi9 : (187146087/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (958282849/5000000000) := imul_nn (187146087/1000000000) (958282849/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5666653889/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (598577103/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30338800651/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6128370793/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp166 rp167 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt240.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt240.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt240.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt240.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2770880801/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2729814583/10000000000) := imul_px (-2770880801/10000000000) (-2729814583/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1451189861/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (747433663/5000000000) := imul_nn (1451189861/10000000000) (747433663/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (90492909/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3255956447/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1986874407/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32136721291/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt241.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt241.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt241.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt241.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1388906337/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2739067463/10000000000) := imul_px (-1388906337/5000000000) (-2739067463/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (544018801/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (45216993/400000000) := imul_nn (544018801/5000000000) (45216993/400000000) hp11 hs11 (by norm_num)
  have hS11 : (58980207/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (64611123/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16439014057/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8316786529/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp170 rp171 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt242.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt242.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt242.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt242.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-22004603/80000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-67860951/250000000) := imul_px (-22004603/80000000) (-67860951/250000000) hp12 hc12 (by norm_num)
  have hi12 : (96505229/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (812723049/10000000000) := imul_nn (96505229/1250000000) (812723049/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2632614961/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2146044/9765625) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16825034973/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6815973833/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt243.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt243.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt243.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt243.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-674902157/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-533287327/2000000000) := imul_px (-674902157/2500000000) (-533287327/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (248537507/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (267351447/5000000000) := imul_nn (248537507/5000000000) (267351447/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5332223589/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4863985691/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (26677457/7812500) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34614572059/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp174 rp175 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt244.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt244.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt244.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt244.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2632521429/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-260201777/1000000000) := imul_px (-2632521429/10000000000) (-260201777/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (256593337/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (292496001/10000000000) := imul_nn (256593337/10000000000) (292496001/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3982372509/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7466003461/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34403738297/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1745353403/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp176 rp177 h1 h2
  have hx15 : (1630379/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1637205/524288) := imul_nn (1630379/524288) (1637205/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3191/1024) (3413/524288) (by norm_num) hx15
  have hc15 : (-9998431133/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-249872877/250000000) := cos_encl2 _ (3191/1024) (isub (-9998431133/10000000000) (-249872877/250000000) (imul_py (-1249597377/1250000000) (-9996567197/10000000000) pt245.1 hd15.1 (by norm_num)) (imul_px (-1652117/10000000000) (1652117/10000000000) pt245.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (188707689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1275467/40000000) := sin_encl2 _ (3191/1024) (iadd (188707689/10000000000) (1275467/40000000) (imul_nn (25378453/1000000000) (253789909/10000000000) pt245.2 hd15.1 (by norm_num)) (imul_nx (-65076841/10000000000) (65076841/10000000000) pt245.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-510884111/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1263324737/5000000000) := imul_px (-510884111/2000000000) (-1263324737/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (1908163/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (81464759/10000000000) := imul_nn (1908163/400000000) (81464759/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10519165573/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1998530587/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8612860593/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34988532819/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp178 rp179 h1 h2
  have hx16 : (1669185/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1676223/524288) := imul_nn (1669185/524288) (1676223/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3267/1024) (3519/524288) (by norm_num) hx16
  have hc16 : (-9991353711/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4992287743/5000000000) := cos_encl2 _ (3267/1024) (isub (-9991353711/10000000000) (-4992287743/5000000000) (imul_py (-9988077091/10000000000) (-4993926053/5000000000) pt246.1 hd16.1 (by norm_num)) (imul_nx (-163831/500000000) (163831/500000000) pt246.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-138803951/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-21056283/500000000) := sin_encl2 _ (3267/1024) (iadd (-138803951/2500000000) (-21056283/500000000) (imul_py (-488176231/10000000000) (-488165233/10000000000) pt246.2 hd16.1 (by norm_num)) (imul_nx (-67039573/10000000000) (67039573/10000000000) pt246.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-98837341/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-7633297/31250000) := imul_px (-98837341/400000000) (-7633297/31250000) hp16 hc16 (by norm_num)
  have hi16 : (-17163607/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-103025383/10000000000) := imul_px (-17163607/1250000000) (-103025383/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6495049549/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-497412319/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8578533379/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8721376859/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp180 rp181 h1 h2
  have hx17 : (1705749/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1712875/524288) := imul_nn (1705749/524288) (1712875/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6677/2048) (3563/524288) (by norm_num) hx17
  have hc17 : (-2484431319/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4960702819/5000000000) := cos_encl2 _ (6677/2048) (isub (-2484431319/2500000000) (-4960702819/5000000000) (imul_py (-4964840053/5000000000) (-1241181351/1250000000) pt247.1 hd17.1 (by norm_num)) (imul_nx (-804517/1000000000) (804517/1000000000) pt247.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-39103461/312500000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1116321519/10000000000) := sin_encl2 _ (6677/2048) (iadd (-39103461/312500000) (-1116321519/10000000000) (imul_py (-236765961/2000000000) (-591901233/5000000000) pt247.2 hd17.1 (by norm_num)) (imul_nx (-67480947/10000000000) (67480947/10000000000) pt247.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2383726147/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1176808029/5000000000) := imul_px (-2383726147/10000000000) (-1176808029/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-18759211/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-52964113/2000000000) := imul_px (-18759211/625000000) (-52964113/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3074765049/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14788924033/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1700699307/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (34620686871/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp182 rp183 h1 h2
  have hx18 : (1740313/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1747431/524288) := imul_nn (1740313/524288) (1747431/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1703/512) (3559/524288) (by norm_num) hx18
  have hc18 : (-393703773/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9817450473/10000000000) := cos_encl2 _ (1703/512) (isub (-393703773/400000000) (-9817450473/10000000000) (imul_py (-2457533911/2500000000) (-4914954577/5000000000) pt248.1 hd18.1 (by norm_num)) (imul_nx (-12458681/10000000000) (12458681/10000000000) pt248.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-475514661/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-442139361/2500000000) := sin_encl2 _ (1703/512) (iadd (-475514661/2500000000) (-442139361/2500000000) (imul_py (-458832297/2500000000) (-18352869/100000000) pt248.2 hd18.1 (by norm_num)) (imul_nx (-4170591/625000000) (4170591/625000000) pt248.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-229387751/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-565581763/2500000000) := imul_px (-229387751/1000000000) (-565581763/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-443286537/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-203772627/5000000000) := imul_px (-443286537/10000000000) (-203772627/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3533540551/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3410250217/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33570699603/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (34213141617/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp184 rp185 h1 h2
  have hx19 : (3545299/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3560237/1048576) := imul_nn (3545299/1048576) (3560237/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6939/2048) (7469/1048576) (by norm_num) hx19
  have hc19 : (-2428722309/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9679868847/10000000000) := cos_encl2 _ (6939/2048) (isub (-2428722309/2500000000) (-9679868847/10000000000) (imul_py (-303046939/312500000) (-1939451207/2000000000) pt249.1 hd19.1 (by norm_num)) (imul_nx (-4346797/2500000000) (4346797/2500000000) pt249.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2510069721/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2371857307/10000000000) := sin_encl2 _ (6939/2048) (iadd (-2510069721/10000000000) (-2371857307/10000000000) (imul_py (-2440994477/10000000000) (-2440932551/10000000000) pt249.2 hd19.1 (by norm_num)) (imul_nx (-17268811/2500000000) (17268811/2500000000) pt249.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-110163121/500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1085105847/5000000000) := imul_px (-110163121/500000000) (-1085105847/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-22770583/400000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-132941689/2500000000) := imul_px (-22770583/400000000) (-132941689/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-794838607/400000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19221462779/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (8250358757/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (33681374861/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp186 rp187 h1 h2
  have hx20 : (1803591/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1811129/524288) := imul_nn (1803591/524288) (1811129/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1765/512) (3769/524288) (by norm_num) hx20
  have hc20 : (-9558080087/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9514566453/10000000000) := cos_encl2 _ (1765/512) (isub (-9558080087/10000000000) (-9514566453/10000000000) (imul_py (-9536446479/10000000000) (-9536200061/10000000000) pt250.1 hd20.1 (by norm_num)) (imul_nx (-2704201/1250000000) (2704201/1250000000) pt250.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3077905767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-58814337/200000000) := sin_encl2 _ (1765/512) (iadd (-3077905767/10000000000) (-58814337/200000000) (imul_py (-3009350189/10000000000) (-752318107/2500000000) pt250.2 hd20.1 (by norm_num)) (imul_nx (-34277789/5000000000) (34277789/5000000000) pt250.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2112388833/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-519576429/2500000000) := imul_px (-2112388833/10000000000) (-519576429/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-136046857/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-80294103/1250000000) := imul_px (-136046857/2000000000) (-80294103/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-2747919251/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-4259953699/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (32321200743/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (33039022037/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp188 rp189 h1 h2
  have hx21 : (916487/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (920313/262144) := imul_nn (916487/262144) (920313/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7175/2048) (1913/262144) (by norm_num) hx21
  have hc21 : (-375134177/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1865288323/2000000000) := cos_encl2 _ (7175/2048) (isub (-375134177/400000000) (-1865288323/2000000000) (imul_py (-1870504507/2000000000) (-1870454701/2000000000) pt251.1 hd21.1 (by norm_num)) (imul_nx (-2583189/1000000000) (2583189/1000000000) pt251.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-451008713/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-867868771/2500000000) := sin_encl2 _ (7175/2048) (iadd (-451008713/1250000000) (-867868771/2500000000) (imul_py (-1769909761/5000000000) (-1769862633/5000000000) pt251.2 hd21.1 (by norm_num)) (imul_nx (-34125091/5000000000) (34125091/5000000000) pt251.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1011165829/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-3179773/16000000) := imul_px (-1011165829/5000000000) (-3179773/16000000) hp21 hc21 (by norm_num)
  have hi21 : (-77803773/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-184932917/2500000000) := imul_px (-77803773/1000000000) (-184932917/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-12002842833/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1164356331/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (31543163013/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (32299290369/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp190 rp191 h1 h2
  have hx22 : (3722307/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3737533/1048576) := imul_nn (3722307/1048576) (3737533/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7285/2048) (7613/1048576) (by norm_num) hx22
  have hc22 : (-143411067/156250000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2279862531/2500000000) := cos_encl2 _ (7285/2048) (isub (-143411067/156250000) (-2279862531/2500000000) (imul_py (-9148999773/10000000000) (-9148758639/10000000000) pt252.1 hd22.1 (by norm_num)) (imul_nx (-5861703/2000000000) (5861703/2000000000) pt252.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-16412923/40000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1985137487/5000000000) := sin_encl2 _ (7285/2048) (iadd (-16412923/40000000) (-1985137487/5000000000) (imul_py (-201840303/500000000) (-252293729/625000000) pt252.2 hd22.1 (by norm_num)) (imul_nx (-6642469/1000000000) (6642469/1000000000) pt252.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1933338127/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-94894139/500000000) := imul_px (-1933338127/10000000000) (-94894139/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-43215657/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-826268733/10000000000) := imul_px (-43215657/500000000) (-826268733/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25939023793/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-125925047/50000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (30678849873/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (7868255409/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp192 rp193 h1 h2
  have hx23 : (3775837/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3791523/1048576) := imul_nn (3775837/1048576) (3791523/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3695/1024) (7843/1048576) (by norm_num) hx23
  have hc23 : (-8963764747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4448096267/5000000000) := cos_encl2 _ (3695/1024) (isub (-8963764747/10000000000) (-4448096267/5000000000) (imul_py (-8930103541/10000000000) (-446492687/500000000) pt253.1 hd23.1 (by norm_num)) (imul_nx (-16830603/5000000000) (16830603/5000000000) pt253.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1141788847/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-886688217/2000000000) := sin_encl2 _ (3695/1024) (iadd (-1141788847/2500000000) (-886688217/2000000000) (imul_py (-4500361181/10000000000) (-1125058823/2500000000) pt253.2 hd23.1 (by norm_num)) (imul_nx (-66794207/10000000000) (66794207/10000000000) pt253.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1846322629/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-905047747/5000000000) := imul_px (-1846322629/10000000000) (-905047747/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-94072553/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-451032939/5000000000) := imul_px (-94072553/1000000000) (-451032939/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13892673211/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13497552447/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (29738124343/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (15285477879/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp194 rp195 h1 h2
  have hx24 : (1913525/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1921355/524288) := imul_nn (1913525/524288) (1921355/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3745/1024) (3915/524288) (by norm_num) hx24
  have hc24 : (-8736623349/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2165685151/2500000000) := cos_encl2 _ (3745/1024) (isub (-8736623349/10000000000) (-2165685151/2500000000) (imul_py (-8699803253/10000000000) (-86995607/100000000) pt254.1 hd24.1 (by norm_num)) (imul_nx (-287657/78125000) (287657/78125000) pt254.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4995828143/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4865763111/10000000000) := sin_encl2 _ (3745/1024) (iadd (-4995828143/10000000000) (-4865763111/10000000000) (imul_py (-1232716091/2500000000) (-493072689/1000000000) pt254.2 hd24.1 (by norm_num)) (imul_nx (-64963779/10000000000) (64963779/10000000000) pt254.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-880677477/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-862455161/5000000000) := imul_px (-880677477/5000000000) (-862455161/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-100718851/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-968862557/10000000000) := imul_px (-100718851/1000000000) (-968862557/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-461667209/156250000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-1795000951/625000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (28730935833/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (29602093201/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp196 rp197 h1 h2
  have hx25 : (3875995/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3892069/1048576) := imul_nn (3875995/1048576) (3892069/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3793/1024) (8037/1048576) (by norm_num) hx25
  have hc25 : (-1700014801/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4209036239/5000000000) := cos_encl2 _ (3793/1024) (isub (-1700014801/2000000000) (-4209036239/5000000000) (imul_py (-8459197481/10000000000) (-4229474501/5000000000) pt255.1 hd25.1 (by norm_num)) (imul_nx (-10219131/2500000000) (10219131/2500000000) pt255.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-674742393/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2634054199/5000000000) := sin_encl2 _ (3793/1024) (iadd (-674742393/1250000000) (-2634054199/5000000000) (imul_py (-2666551049/5000000000) (-1333236361/2500000000) pt255.2 hd25.1 (by norm_num)) (imul_nx (-32418523/5000000000) (32418523/5000000000) pt255.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-839387081/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1641802547/10000000000) := imul_px (-839387081/5000000000) (-1641802547/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1066099043/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1027455371/10000000000) := imul_px (-1066099043/10000000000) (-1027455371/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-15612737769/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-30361817763/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (2766483679/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (2857463783/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp198 rp199 h1 h2
  have hx26 : (1961739/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1969909/524288) := imul_nn (1961739/524288) (1969909/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7679/2048) (4085/524288) (by norm_num) hx26
  have hc26 : (-8252885509/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8163632177/10000000000) := cos_encl2 _ (7679/2048) (isub (-8252885509/10000000000) (-8163632177/10000000000) (imul_py (-4104191711/5000000000) (-1026016783/1250000000) pt256.1 hd26.1 (by norm_num)) (imul_nx (-44502087/10000000000) (44502087/10000000000) pt256.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-2887780823/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5647476721/10000000000) := sin_encl2 _ (7679/2048) (iadd (-2887780823/5000000000) (-5647476721/10000000000) (imul_py (-5711605869/10000000000) (-2855716249/5000000000) pt256.2 hd26.1 (by norm_num)) (imul_nx (-63955777/10000000000) (63955777/10000000000) pt256.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-399514181/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-390195257/2500000000) := imul_px (-399514181/2500000000) (-390195257/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-223671469/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-269931151/2500000000) := imul_px (-223671469/2000000000) (-269931151/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-16411766131/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31922598791/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5309295889/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (13747456613/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp200 rp201 h1 h2
  have hx27 : (3968925/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3985507/1048576) := imul_nn (3968925/1048576) (3985507/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (971/256) (8291/1048576) (by norm_num) hx27
  have hc27 : (-1600088129/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7904315767/10000000000) := cos_encl2 _ (971/256) (isub (-1600088129/2000000000) (-7904315767/10000000000) (imul_py (-7952502503/10000000000) (-7952253909/10000000000) pt257.1 hd27.1 (by norm_num)) (imul_nx (-23969071/5000000000) (23969071/5000000000) pt257.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6125692957/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-599974393/1000000000) := sin_encl2 _ (971/256) (iadd (-6125692957/10000000000) (-599974393/1000000000) (imul_py (-1212562641/2000000000) (-3031311841/5000000000) pt257.2 hd27.1 (by norm_num)) (imul_nx (-7859969/1250000000) (7859969/1250000000) pt257.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-189998899/1250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1482516677/10000000000) := imul_px (-189998899/1250000000) (-1482516677/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-581905407/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-281324807/2500000000) := imul_px (-581905407/5000000000) (-281324807/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-17171761727/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8351278867/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (25382668631/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (13184806999/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp202 rp203 h1 h2
  have hx28 : (1003093/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1007275/262144) := imul_nn (1003093/262144) (1007275/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7853/2048) (2091/262144) (by norm_num) hx28
  have hc28 : (-7745046459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7642900577/10000000000) := cos_encl2 _ (7853/2048) (isub (-7745046459/10000000000) (-7642900577/10000000000) (imul_py (-7694095903/10000000000) (-7693851133/10000000000) pt258.1 hd28.1 (by norm_num)) (imul_nx (-12737639/2500000000) (12737639/2500000000) pt258.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3224464751/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-632598189/1000000000) := sin_encl2 _ (7853/2048) (iadd (-3224464751/5000000000) (-632598189/1000000000) (imul_py (-6387557299/10000000000) (-6387354093/10000000000) pt258.2 hd28.1 (by norm_num)) (imul_nx (-61372203/10000000000) (61372203/10000000000) pt258.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1444749023/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1407255493/10000000000) := imul_px (-1444749023/10000000000) (-1407255493/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-240594673/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1164776733/10000000000) := imul_px (-240594673/2000000000) (-1164776733/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35788272477/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34812370961/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (12089847633/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5040967453/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp204 rp205 h1 h2
  have hx29 : (2027467/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2035765/524288) := imul_nn (2027467/524288) (2035765/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (31/8) (4149/524288) (by norm_num) hx29
  have hc29 : (-3740976101/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7375771681/10000000000) := cos_encl2 _ (31/8) (isub (-3740976101/5000000000) (-7375771681/10000000000) (imul_py (-1857244563/2500000000) (-7428745631/10000000000) pt259.1 hd29.1 (by norm_num)) (imul_nx (-1059479/200000000) (1059479/200000000) pt259.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1688209537/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6635048769/10000000000) := sin_encl2 _ (31/8) (iadd (-1688209537/2500000000) (-6635048769/10000000000) (imul_py (-6694048263/10000000000) (-3346919327/5000000000) pt259.2 hd29.1 (by norm_num)) (imul_nx (-11757977/2000000000) (11757977/2000000000) pt259.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1371209631/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-667041967/5000000000) := imul_px (-1371209631/10000000000) (-667041967/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-618792827/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-600053279/5000000000) := imul_px (-618792827/5000000000) (-600053279/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-9289870527/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-7229290979/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (5735527403/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (24004730707/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp206 rp207 h1 h2
  have hx30 : (4095803/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4112581/1048576) := imul_nn (4095803/1048576) (4112581/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (501/128) (8389/1048576) (by norm_num) hx30
  have hc30 : (-1443545291/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3552913517/5000000000) := cos_encl2 _ (501/128) (isub (-1443545291/2000000000) (-3552913517/5000000000) (imul_py (-3580945673/5000000000) (-7161662143/10000000000) pt260.1 hd30.1 (by norm_num)) (imul_nx (-55835109/10000000000) (55835109/10000000000) pt260.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1759090059/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3460770633/5000000000) := sin_encl2 _ (501/128) (iadd (-1759090059/2500000000) (-3460770633/5000000000) (imul_py (-6979062427/10000000000) (-279153563/400000000) pt260.2 hd30.1 (by norm_num)) (imul_nx (-57297809/10000000000) (57297809/10000000000) pt260.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-325094871/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-315830187/2500000000) := imul_px (-325094871/2500000000) (-315830187/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-253540739/2000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-123055721/1000000000) := imul_px (-253540739/2000000000) (-123055721/1000000000) hp30 hs30 (by norm_num)
  have hS30 : (-4807482699/1250000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37409775643/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (21674405917/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (22774173497/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp208 rp209 h1 h2
  have hx31 : (4135063/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4152169/1048576) := imul_nn (4135063/1048576) (4152169/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8093/2048) (8553/1048576) (by norm_num) hx31
  have hc31 : (-6953577683/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3417591881/5000000000) := cos_encl2 _ (8093/2048) (isub (-6953577683/10000000000) (-3417591881/5000000000) (imul_py (-6894495401/10000000000) (-1723566511/2500000000) pt261.1 hd31.1 (by norm_num)) (imul_nx (-29541141/5000000000) (29541141/5000000000) pt261.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1459914803/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7186859337/10000000000) := sin_encl2 _ (8093/2048) (iadd (-1459914803/2000000000) (-7186859337/10000000000) (imul_py (-7243337157/10000000000) (-1448619239/2000000000) pt261.2 hd31.1 (by norm_num)) (imul_nx (-28118429/5000000000) (28118429/5000000000) pt261.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-30806487/250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-18674017/156250000) := imul_px (-30806487/250000000) (-18674017/156250000) hp31 hc31 (by norm_num)
  have hi31 : (-646787143/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-125662783/1000000000) := imul_px (-646787143/5000000000) (-125662783/1000000000) hp31 hs31 (by norm_num)
  have hS31 : (-2480757567/625000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38604912731/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (20380831631/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (21517545667/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp210 rp211 h1 h2
  have hx32 : (2086737/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2095279/524288) := imul_nn (2086737/524288) (2095279/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (1021/256) (4271/524288) (by norm_num) hx32
  have hc32 : (-1671424059/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6563430259/10000000000) := cos_encl2 _ (1021/256) (isub (-1671424059/2500000000) (-6563430259/10000000000) (imul_py (-1324934631/2000000000) (-331222667/500000000) pt262.1 hd32.1 (by norm_num)) (imul_nx (-61023081/10000000000) (61023081/10000000000) pt262.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7544874679/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1859173289/2500000000) := sin_encl2 _ (1021/256) (iadd (-7544874679/10000000000) (-1859173289/2500000000) (imul_py (-1872727049/2500000000) (-7490659639/10000000000) pt262.2 hd32.1 (by norm_num)) (imul_nx (-53966483/10000000000) (53966483/10000000000) pt262.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1165983643/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1129266729/10000000000) := imul_px (-1165983643/10000000000) (-1129266729/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-657912067/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1279515409/10000000000) := imul_px (-657912067/5000000000) (-1279515409/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-8171620943/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-1986708973/500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (19065007497/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (10119015129/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp212 rp213 h1 h2
  have hx33 : (2105289/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2114103/524288) := imul_nn (2105289/524288) (2114103/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8241/2048) (4407/524288) (by norm_num) hx33
  have hc33 : (-320921123/500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-6288376673/10000000000) := cos_encl2 _ (8241/2048) (isub (-320921123/500000000) (-6288376673/10000000000) (imul_py (-1270702359/2000000000) (-3176643669/5000000000) pt263.1 hd33.1 (by norm_num)) (imul_nx (-12982133/2000000000) (12982133/2000000000) pt263.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-777563897/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1533710983/2000000000) := sin_encl2 _ (8241/2048) (iadd (-777563897/1000000000) (-1533710983/2000000000) (imul_py (-1930558337/2500000000) (-7721960537/10000000000) pt263.2 hd33.1 (by norm_num)) (imul_nx (-26702811/5000000000) (26702811/5000000000) pt263.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-275537087/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-532583639/5000000000) := imul_px (-275537087/2500000000) (-532583639/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-133520467/1000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-649475547/5000000000) := imul_px (-133520467/1000000000) (-649475547/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-41960253063/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-20399673369/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (17729802827/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (4734769791/2500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp214 rp215 h1 h2
  have hx34 : (4246527/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4263937/1048576) := imul_nn (4246527/1048576) (4263937/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8311/2048) (8705/1048576) (by norm_num) hx34
  have hc34 : (-6151781729/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-6019826103/10000000000) := cos_encl2 _ (8311/2048) (isub (-6151781729/10000000000) (-6019826103/10000000000) (imul_py (-243436351/400000000) (-6085699057/10000000000) pt264.1 hd34.1 (by norm_num)) (imul_nx (-32936477/5000000000) (32936477/5000000000) pt264.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7985365403/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-246376399/312500000) := sin_encl2 _ (8311/2048) (iadd (-7985365403/10000000000) (-246376399/312500000) (imul_py (-7934841801/10000000000) (-793456837/1000000000) pt264.2 hd34.1 (by norm_num)) (imul_nx (-25261801/5000000000) (25261801/5000000000) pt264.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-208117923/2000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-200867353/2000000000) := imul_px (-208117923/2000000000) (-200867353/2000000000) hp34 hc34 (by norm_num)
  have hi34 : (-168843123/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-657679797/5000000000) := imul_px (-168843123/1250000000) (-657679797/5000000000) hp34 hs34 (by norm_num)
  have hS34 : (-21500421339/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41803683503/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (16379057843/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (1762371957/1000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp216 rp217 h1 h2
  have hx35 : (4281185/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4298911/1048576) := imul_nn (4281185/1048576) (4298911/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8379/2048) (8863/1048576) (by norm_num) hx35
  have hc35 : (-735985067/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5750194087/10000000000) := cos_encl2 _ (8379/2048) (isub (-735985067/1250000000) (-5750194087/10000000000) (imul_py (-5819141247/10000000000) (-45460417/78125000) pt265.1 hd35.1 (by norm_num)) (imul_nx (-68739289/10000000000) (68739289/10000000000) pt265.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-63919439/78125000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2020756521/2500000000) := sin_encl2 _ (8379/2048) (iadd (-63919439/78125000) (-2020756521/2500000000) (imul_py (-1016562799/1250000000) (-2033052971/2500000000) pt265.2 hd35.1 (by norm_num)) (imul_nx (-245929/50000000) (245929/50000000) pt265.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-245376991/2500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-189066703/2000000000) := imul_px (-245376991/2500000000) (-189066703/2000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1363885029/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1328851747/10000000000) := imul_px (-1363885029/10000000000) (-1328851747/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-21991175321/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-21374508509/5000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (7507586407/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (16294867823/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp218 rp219 h1 h2
  have hx36 : (4315359/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4333345/1048576) := imul_nn (4315359/1048576) (4333345/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4223/1024) (8993/1048576) (by norm_num) hx36
  have hc36 : (-5621364069/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-1095694937/2000000000) := cos_encl2 _ (4223/1024) (isub (-5621364069/10000000000) (-1095694937/2000000000) (imul_py (-1110004287/2000000000) (-5549817319/10000000000) pt266.1 hd36.1 (by norm_num)) (imul_nx (-35671317/5000000000) (35671317/5000000000) pt266.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8366088337/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-1033823009/1250000000) := sin_encl2 _ (4223/1024) (iadd (-8366088337/10000000000) (-1033823009/1250000000) (imul_py (-8318489171/10000000000) (-4159091619/5000000000) pt266.2 hd36.1 (by norm_num)) (imul_nx (-23799583/5000000000) (23799583/5000000000) pt266.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-92387137/1000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-887870139/10000000000) := imul_px (-92387137/1000000000) (-887870139/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1374966893/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1340373927/10000000000) := imul_px (-1374966893/10000000000) (-1340373927/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-11226555503/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-43636887157/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (13640205921/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1869311737/1250000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp220 rp221 h1 h2
  have hx37 : (4348137/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4366103/1048576) := imul_nn (4348137/1048576) (4366103/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4255/1024) (8983/1048576) (by norm_num) hx37
  have hc37 : (-5360115293/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2607246547/5000000000) := cos_encl2 _ (4255/1024) (isub (-5360115293/10000000000) (-2607246547/5000000000) (imul_py (-2643700603/5000000000) (-5287207181/10000000000) pt267.1 hd37.1 (by norm_num)) (imul_nx (-72714087/10000000000) (72714087/10000000000) pt267.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-1066641761/1250000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8442229807/10000000000) := sin_encl2 _ (4255/1024) (iadd (-1066641761/1250000000) (-8442229807/10000000000) (imul_py (-8487837681/10000000000) (-4243763107/5000000000) pt267.2 hd37.1 (by norm_num)) (imul_nx (-45296407/10000000000) (45296407/10000000000) pt267.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-868856251/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-833411161/10000000000) := imul_px (-868856251/10000000000) (-833411161/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-691595841/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-674643577/5000000000) := imul_px (-691595841/5000000000) (-674643577/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-45775078263/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-22235149159/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (12257014239/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (6802603371/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp222 rp223 h1 h2
  have hx38 : (4380403/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4398349/1048576) := imul_nn (4380403/1048576) (4398349/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8573/2048) (8973/1048576) (by norm_num) hx38
  have hc38 : (-5097830817/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-4949666069/10000000000) := cos_encl2 _ (8573/2048) (isub (-5097830817/10000000000) (-4949666069/10000000000) (imul_py (-1004768083/2000000000) (-5023656471/10000000000) pt268.1 hd38.1 (by norm_num)) (imul_nx (-36995201/5000000000) (36995201/5000000000) pt268.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-1737887311/2000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2150784689/2500000000) := sin_encl2 _ (8573/2048) (iadd (-1737887311/2000000000) (-2150784689/2500000000) (imul_py (-4323222973/5000000000) (-1729225873/2000000000) pt268.2 hd38.1 (by norm_num)) (imul_nx (-42990609/10000000000) (42990609/10000000000) pt268.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-815310317/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-124871/1600000) := imul_px (-815310317/10000000000) (-124871/1600000) hp38 hc38 (by norm_num)
  have hi38 : (-1389725851/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-67825443/500000000) := imul_px (-1389725851/10000000000) (-67825443/500000000) hp38 hs38 (by norm_num)
  have hS38 : (-2329519429/500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-11312685517/2500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (2716822097/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (6124348941/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp224 rp225 h1 h2
  have hx39 : (1102865/262144) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (1107439/262144) := imul_nn (1102865/262144) (1107439/262144) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4317/1024) (2287/262144) (by norm_num) hx39
  have hc39 : (-4840819687/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4687227907/10000000000) := cos_encl2 _ (4317/1024) (isub (-4840819687/10000000000) (-4687227907/10000000000) (imul_py (-4764114449/10000000000) (-952786629/2000000000) pt269.1 hd39.1 (by norm_num)) (imul_nx (-38352619/5000000000) (38352619/5000000000) pt269.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-4416893877/5000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-437516343/500000000) := sin_encl2 _ (4317/1024) (iadd (-4416893877/5000000000) (-437516343/500000000) (imul_py (-4396112303/5000000000) (-1098986251/1250000000) pt269.2 hd39.1 (by norm_num)) (imul_nx (-10390787/2500000000) (10390787/2500000000) pt269.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-152827647/2000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-729378813/10000000000) := imul_px (-152827647/2000000000) (-729378813/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-139444049/1000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-170204627/1250000000) := imul_px (-139444049/1000000000) (-170204627/1250000000) hp39 hs39 (by norm_num)
  have hS39 : (-9470905363/2000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-45980120881/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (4736423949/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (5443530433/5000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp226 rp227 h1 h2
  have hx40 : (4442237/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4460419/1048576) := imul_nn (4442237/1048576) (4460419/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4347/1024) (9091/1048576) (by norm_num) hx40
  have hc40 : (-4581926697/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4426948409/10000000000) := cos_encl2 _ (4347/1024) (isub (-4581926697/10000000000) (-4426948409/10000000000) (imul_py (-4504522201/10000000000) (-900870581/2000000000) pt270.1 hd40.1 (by norm_num)) (imul_nx (-4837781/625000000) (4837781/625000000) pt270.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-896705891/1000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-555538517/625000000) := sin_encl2 _ (4347/1024) (iadd (-896705891/1000000000) (-555538517/625000000) (imul_py (-8928005363/10000000000) (-8927669819/10000000000) pt270.2 hd40.1 (by norm_num)) (imul_nx (-39053547/10000000000) (39053547/10000000000) pt270.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-714102531/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-340038403/5000000000) := imul_px (-714102531/10000000000) (-340038403/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1397534243/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-682743643/5000000000) := imul_px (-1397534243/10000000000) (-682743643/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-24034314673/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-46660197687/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1615062731/2000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (476078679/500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp228 rp229 h1 h2
  have hx41 : (2235911/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2245113/524288) := imul_nn (2235911/524288) (2245113/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (547/128) (4601/524288) (by norm_num) hx41
  have hc41 : (-2164671677/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4170304621/10000000000) := cos_encl2 _ (547/128) (isub (-2164671677/5000000000) (-4170304621/10000000000) (imul_py (-4249905813/10000000000) (-2124871081/5000000000) pt271.1 hd41.1 (by norm_num)) (imul_nx (-79437541/10000000000) (79437541/10000000000) pt271.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9089273663/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-9014333209/10000000000) := sin_encl2 _ (547/128) (iadd (-9089273663/10000000000) (-9014333209/10000000000) (imul_py (-9051977717/10000000000) (-1810325831/2000000000) pt271.2 hd41.1 (by norm_num)) (imul_nx (-18647973/5000000000) (18647973/5000000000) pt271.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-666393151/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-632667607/10000000000) := imul_px (-666393151/10000000000) (-632667607/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1399064297/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-2188071/16000000) := imul_px (-1399064297/10000000000) (-2188071/16000000) hp41 hs41 (by norm_num)
  have hS41 : (-48735022497/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-23646432647/5000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (3338124679/5000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (1630805841/2000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp230 rp231 h1 h2
  have hx42 : (4500991/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4519425/1048576) := imul_nn (4500991/1048576) (4519425/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8809/2048) (9217/1048576) (by norm_num) hx42
  have hc42 : (-2038466639/5000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-122363353/312500000) := cos_encl2 _ (8809/2048) (isub (-2038466639/5000000000) (-122363353/312500000) (imul_py (-1998178741/5000000000) (-999050773/2500000000) pt272.1 hd42.1 (by norm_num)) (imul_nx (-20143949/2500000000) (20143949/2500000000) pt272.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9201868301/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4565629037/5000000000) := sin_encl2 _ (8809/2048) (iadd (-9201868301/10000000000) (-4565629037/5000000000) (imul_py (-4583370127/5000000000) (-9166386121/10000000000) pt272.2 hd42.1 (by norm_num)) (imul_nx (-35128047/10000000000) (35128047/10000000000) pt272.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-154991759/2500000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-293403019/5000000000) := imul_px (-154991759/2500000000) (-293403019/5000000000) hp42 hc42 (by norm_num)
  have hi42 : (-1399300559/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1368433961/10000000000) := imul_px (-1399300559/10000000000) (-1368433961/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-49354989533/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-11969917833/2500000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (5276948799/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (1696398811/2500000000) := SI_step 41 hI41 hi42 (by norm_num)
  have e1 := imul_nx (23565775733/10000000000) (24484701839/10000000000) hM hS42 (by norm_num)
  have e2 := imul_nn (3030122943/5000000000) (1956159879/2500000000) hT hI42 (by norm_num)
  have e3 := icmul (-3254826939/1250000000) (-6161463399/2500000000) (((42:ℕ)):ℝ) (by positivity) hr42 (by norm_num)
  have hPR : (3587406107/10000000000) ≤ PRe 42 σ t ∧ PRe 42 σ t ≤ (7663487759/10000000000) := iadd (3587406107/10000000000) (7663487759/10000000000) (iadd (29626021619/10000000000) (6461868271/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-28456236153/5000000000) (-10997362009/2000000000) hT hS42 (by norm_num)
  have f2 := imul_py (-3366291391/10000000000) (-2597248237/10000000000) hM hI42 (by norm_num)
  have f3 := icmul (-29385311739/5000000000) (-28737113181/5000000000) (((42:ℕ)):ℝ) (by positivity) hi42 (by norm_num)
  have hPI : (3159002293/10000000000) ≤ PIm 42 σ t ∧ PIm 42 σ t ≤ (893763103/1250000000) := isub (3159002293/10000000000) (893763103/1250000000) (isub (-54315224069/10000000000) (-25810259327/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3587406107/10000000000)^2 ≤ PRe 42 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3159002293/10000000000)^2 ≤ PIm 42 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 42 σ t (129/256) (65/128) (369/320) (2551261/16777216) (3587406107/10000000000) (3159002293/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp42.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨33, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp282 rp283 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1226571871/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (493612673/1000000000) := imul_nn (1226571871/2500000000) (493612673/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (2498028539/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (314115241/625000000) := imul_nn (2498028539/5000000000) (314115241/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3726571871/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1493612673/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2498028539/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (314115241/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp284 rp285 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1732098301/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1769412613/10000000000) := imul_nn (1732098301/10000000000) (1769412613/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (84695493/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (681682627/1250000000) := imul_nn (84695493/156250000) (681682627/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (3327677157/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16705539343/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1041656863/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1309913109/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp286 rp287 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-105661347/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-36347869/5000000000) := imul_px (-105661347/10000000000) (-36347869/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (491830383/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (989125717/2000000000) := imul_nn (491830383/1000000000) (989125717/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (8266362219/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3326568721/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (766743623/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15424933457/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp288 rp289 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1211391183/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-292641049/2500000000) := imul_px (-1211391183/10000000000) (-292641049/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (211012487/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (425629621/1000000000) := imul_nn (211012487/500000000) (425629621/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (3064266651/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15462279409/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (97775611/50000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19681229667/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp290 rp291 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1885041253/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-184081087/1000000000) := imul_px (-1885041253/10000000000) (-184081087/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (176616291/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3573574189/10000000000) := imul_nn (176616291/500000000) (3573574189/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6718146001/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13621468539/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1154372401/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1453425241/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp292 rp293 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2294056077/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2248760941/10000000000) := imul_px (-2294056077/10000000000) (-2248760941/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2909576963/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2953592259/10000000000) := imul_nn (2909576963/10000000000) (2953592259/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (445689437/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5686353799/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25997024983/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5241679223/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp294 rp295 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2537294227/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2493291749/10000000000) := imul_px (-2537294227/10000000000) (-2493291749/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2360387609/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1202310859/5000000000) := imul_nn (2360387609/10000000000) (1202310859/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (4302470849/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8879415849/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1772338287/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28613017833/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp296 rp297 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2670184799/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2627184197/10000000000) := imul_px (-2670184799/10000000000) (-2627184197/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1882833119/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (96366809/500000000) := imul_nn (1882833119/10000000000) (96366809/500000000) hp9 hs9 (by norm_num)
  have hS9 : (5934756899/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1563057913/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30240245711/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30540354013/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp298 rp299 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2730399171/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2689367219/10000000000) := imul_px (-2730399171/10000000000) (-2689367219/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (733603573/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1510860629/10000000000) := imul_nn (733603573/5000000000) (1510860629/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (100136179/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3562864433/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31707452857/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16025607321/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp300 rp301 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1369755521/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2700911949/10000000000) := imul_px (-1369755521/5000000000) (-2700911949/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1108467777/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (143818733/1250000000) := imul_nn (1108467777/10000000000) (143818733/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (232423343/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (215488121/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16407960317/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16600882253/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp302 rp303 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-271516249/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-535819449/2000000000) := imul_px (-271516249/1000000000) (-535819449/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (99354203/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (52206459/625000000) := imul_nn (99354203/1250000000) (52206459/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-562578951/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1817144761/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16805377129/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (680741357/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp304 rp305 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-66663229/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2633157319/10000000000) := imul_px (-66663229/250000000) (-2633157319/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (523895893/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (11247443/200000000) := imul_nn (523895893/10000000000) (11247443/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-1229211241/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6953597/15625000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34134650151/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (432493/125000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp306 rp307 h1 h2
  have hx14 : (3164639/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3178017/1048576) := imul_nn (3164639/1048576) (3178017/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3097/1024) (6689/1048576) (by norm_num) hx14
  have hc14 : (-621180143/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9923764459/10000000000) := cos_encl2 _ (3097/1024) (isub (-621180143/625000000) (-9923764459/10000000000) (imul_py (-993142441/1000000000) (-9931222337/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-3728939/5000000000) (3728939/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (552864271/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232459977/10000000000) := sin_encl2 _ (3097/1024) (iadd (552864271/5000000000) (1232459977/10000000000) (imul_nn (233816473/2000000000) (584553077/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63353823/10000000000) (63353823/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1301036969/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-321433377/1250000000) := imul_px (-1301036969/5000000000) (-321433377/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (143259369/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (80666817/2500000000) := imul_nn (143259369/5000000000) (80666817/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-3759459451/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-877721137/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34421168889/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8730526817/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp308 rp309 h1 h2
  have hx15 : (811861/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (815275/262144) := imul_nn (811861/262144) (815275/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1589/512) (1707/262144) (by norm_num) hx15
  have hc15 : (-1999046087/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9990060859/10000000000) := cos_encl2 _ (1589/512) (isub (-1999046087/2000000000) (-9990060859/10000000000) (imul_py (-1249093947/1250000000) (-4996269859/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2478859/10000000000) (2478859/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (315600527/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (89149593/2000000000) := sin_encl2 _ (1589/512) (iadd (315600527/10000000000) (89149593/2000000000) (imul_nn (38067021/1000000000) (190339141/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-65069683/10000000000) (65069683/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2526732173/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-624712109/2500000000) := imul_px (-2526732173/10000000000) (-624712109/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (315769/40000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (112682317/10000000000) := imul_nn (315769/40000000) (112682317/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-401826043/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2380154383/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34500111139/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7006957917/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp310 rp311 h1 h2
  have hx16 : (1662595/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1669501/524288) := imul_nn (1662595/524288) (1669501/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1627/512) (3453/524288) (by norm_num) hx16
  have hc16 : (-4997924697/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4995436523/5000000000) := cos_encl2 _ (1627/512) (isub (-4997924697/5000000000) (-4995436523/5000000000) (imul_py (-9993469591/10000000000) (-9993252849/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-2379803/10000000000) (2379803/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-427156277/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-295512961/10000000000) := sin_encl2 _ (1627/512) (iadd (-427156277/10000000000) (-295512961/10000000000) (imul_py (-180669269/5000000000) (-3613307/100000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65817739/10000000000) (65817739/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2445416101/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2417866743/10000000000) := imul_px (-2445416101/10000000000) (-2417866743/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-52250429/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-4469773/625000000) := imul_px (-52250429/5000000000) (-4469773/625000000) hp16 hs16 (by norm_num)
  have hS16 : (-1561383397/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-477539371/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (34395610281/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (34963273217/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp312 rp313 h1 h2
  have hx17 : (212361/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (213239/65536) := imul_nn (212361/65536) (213239/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3325/1024) (439/65536) (by norm_num) hx17
  have hc17 : (-1990295263/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-62107177/62500000) := cos_encl2 _ (3325/1024) (isub (-1990295263/2000000000) (-62107177/62500000) (imul_py (-9944423873/10000000000) (-4972100381/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3526221/5000000000) (3526221/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1119435653/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-986184427/10000000000) := sin_encl2 _ (3325/1024) (iadd (-1119435653/10000000000) (-986184427/10000000000) (imul_py (-1052821851/10000000000) (-1052798229/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33306901/5000000000) (33306901/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2360752573/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1165702461/5000000000) := imul_px (-2360752573/10000000000) (-1165702461/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-132779827/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-46274749/2000000000) := imul_px (-132779827/5000000000) (-46274749/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14851819749/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14269889197/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (34130050627/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2170743717/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp314 rp315 h1 h2
  have hx18 : (216635/65536) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (217541/65536) := imul_nn (216635/65536) (217541/65536) hT hL18 (by norm_num)
  have hd18 := dtrig _ (53/16) (453/65536) (by norm_num) hx18
  have hc18 : (-2466516157/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4921158521/5000000000) := cos_encl2 _ (53/16) (isub (-2466516157/2500000000) (-4921158521/5000000000) (imul_py (-9854308543/10000000000) (-9854073127/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2351217/2000000000) (2351217/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-442220181/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-51019049/312500000) := sin_encl2 _ (53/16) (iadd (-442220181/2500000000) (-51019049/312500000) (imul_py (-850382731/5000000000) (-170072483/1000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34057631/5000000000) (34057631/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-35523947/156250000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-28032423/125000000) := imul_px (-35523947/156250000) (-28032423/125000000) hp18 hc18 (by norm_num)
  have hi18 : (-203810139/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-371993723/10000000000) := imul_px (-203810139/5000000000) (-371993723/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-17125352357/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16512483037/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33722430349/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (34359905749/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp316 rp317 h1 h2
  have hx19 : (3531099/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3545765/1048576) := imul_nn (3531099/1048576) (3545765/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6911/2048) (7333/1048576) (by norm_num) hx19
  have hc19 : (-4873054749/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9713587903/10000000000) := cos_encl2 _ (6911/2048) (isub (-4873054749/5000000000) (-9713587903/10000000000) (imul_py (-1945993533/2000000000) (-1216216217/1250000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-16141833/10000000000) (16141833/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1188115981/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-280010809/1250000000) := sin_encl2 _ (6911/2048) (iadd (-1188115981/5000000000) (-280010809/1250000000) (imul_py (-2308187439/10000000000) (-461626199/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68044523/10000000000) (68044523/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2185065651/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1076433423/5000000000) := imul_px (-2185065651/10000000000) (-1076433423/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-532748257/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-248240297/5000000000) := imul_px (-532748257/10000000000) (-248240297/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2413802251/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18665349883/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (8297420523/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6772685031/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp318 rp319 h1 h2
  have hx20 : (449101/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (450995/131072) := imul_nn (449101/131072) (450995/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (879/256) (947/131072) (by norm_num) hx20
  have hc20 : (-9597496049/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-477782439/500000000) := cos_encl2 _ (879/256) (isub (-9597496049/10000000000) (-477782439/500000000) (imul_py (-4788348697/5000000000) (-1915289487/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-4159731/2000000000) (4159731/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2947883887/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-280942477/1000000000) := sin_encl2 _ (879/256) (iadd (-2947883887/10000000000) (-280942477/1000000000) (imul_py (-2878691897/10000000000) (-71965419/250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-6919199/1000000000) (6919199/1000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-524105807/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2062996261/10000000000) := imul_px (-524105807/2500000000) (-2062996261/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-643919229/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-151633681/2500000000) := imul_px (-643919229/10000000000) (-151633681/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-5351710309/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-647760817/312500000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (32545762863/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (33256890431/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp320 rp321 h1 h2
  have hx21 : (3651217/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3666287/1048576) := imul_nn (3651217/1048576) (3666287/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3573/1024) (7535/1048576) (by norm_num) hx21
  have hc21 : (-4713095189/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9376982151/10000000000) := cos_encl2 _ (3573/1024) (isub (-4713095189/5000000000) (-9376982151/10000000000) (imul_py (-2350426909/2500000000) (-9401464893/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-12241371/5000000000) (12241371/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1737297979/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-3339387851/10000000000) := sin_encl2 _ (3573/1024) (iadd (-1737297979/5000000000) (-3339387851/10000000000) (imul_py (-212939743/625000000) (-3406947921/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6756007/1000000000) (6756007/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2008616257/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-493626473/2500000000) := imul_px (-2008616257/10000000000) (-493626473/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-740397727/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-351586517/5000000000) := imul_px (-740397727/10000000000) (-351586517/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23415457493/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5675713009/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1987835321/625000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (32553717397/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp322 rp323 h1 h2
  have hx22 : (926703/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (930577/262144) := imul_nn (926703/262144) (930577/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7255/2048) (1937/262144) (by norm_num) hx22
  have hc22 : (-2308995949/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9178062847/10000000000) := cos_encl2 _ (7255/2048) (isub (-2308995949/2500000000) (-9178062847/10000000000) (imul_py (-2301787249/2500000000) (-9206897647/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-72087/25000000) (72087/25000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3970391463/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1917110209/5000000000) := sin_encl2 _ (7255/2048) (iadd (-3970391463/10000000000) (-1917110209/5000000000) (imul_py (-3902359207/10000000000) (-1951126337/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-265751/39062500) (265751/39062500) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1922137791/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-943577999/5000000000) := imul_px (-1922137791/10000000000) (-943577999/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-826294161/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-394188413/5000000000) := imul_px (-826294161/10000000000) (-394188413/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-6334398821/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12295004017/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (1239162839/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (31765340571/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp324 rp325 h1 h2
  have hx23 : (3760425/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3776215/1048576) := imul_nn (3760425/1048576) (3776215/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (115/32) (7895/1048576) (by norm_num) hx23
  have hc23 : (-902796223/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8961915533/10000000000) := cos_encl2 _ (115/32) (isub (-902796223/1000000000) (-8961915533/10000000000) (imul_py (-2248766591/2500000000) (-8994811399/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-16447933/5000000000) (16447933/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-88735943/200000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-268826309/625000000) := sin_encl2 _ (115/32) (iadd (-88735943/200000000) (-268826309/625000000) (imul_py (-546133871/1250000000) (-2184473563/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-33863091/5000000000) (33863091/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-229613647/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-360254003/2000000000) := imul_px (-229613647/1250000000) (-360254003/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-180550011/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-86450941/1000000000) := imul_px (-180550011/2000000000) (-86450941/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1358725223/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26391278049/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (751908023/250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (30900831161/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp326 rp327 h1 h2
  have hx24 : (3811467/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3827573/1048576) := imul_nn (3811467/1048576) (3827573/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1865/512) (8053/1048576) (by norm_num) hx24
  have hc24 : (-2201995687/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4366976049/5000000000) := cos_encl2 _ (1865/512) (isub (-2201995687/2500000000) (-4366976049/5000000000) (imul_py (-8771096757/10000000000) (-8770838089/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-36885991/10000000000) (36885991/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4870262873/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-591924781/1250000000) := sin_encl2 _ (1865/512) (iadd (-4870262873/10000000000) (-591924781/1250000000) (imul_py (-2401450691/5000000000) (-4802759739/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-67361491/10000000000) (67361491/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1753833319/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-10735209/62500000) := imul_px (-1753833319/10000000000) (-10735209/62500000) hp24 hc24 (by norm_num)
  have hi24 : (-193951999/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-465635619/5000000000) := imul_px (-193951999/2000000000) (-465635619/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28928337779/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28108911489/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (1164262437/400000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (29969559923/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp328 rp329 h1 h2
  have hx25 : (482509/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (484531/131072) := imul_nn (482509/131072) (484531/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7555/2048) (1011/131072) (by norm_num) hx25
  have hc25 : (-8579094587/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-531159587/625000000) := cos_encl2 _ (7555/2048) (isub (-8579094587/10000000000) (-531159587/625000000) (imul_py (-8538950997/10000000000) (-4269348491/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-4014359/1000000000) (4014359/1000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-527031519/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-128460827/250000000) := sin_encl2 _ (7555/2048) (iadd (-527031519/1000000000) (-128460827/250000000) (imul_py (-2602225773/5000000000) (-1301074181/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-16465911/2500000000) (16465911/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-836604871/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1636788557/10000000000) := imul_px (-836604871/5000000000) (-1636788557/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1027887341/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-247410591/2500000000) := imul_px (-1027887341/10000000000) (-247410591/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-30601547521/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-14872850023/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (1754917099/625000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (28979917559/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp330 rp331 h1 h2
  have hx26 : (3907049/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3923479/1048576) := imul_nn (3907049/1048576) (3923479/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7647/2048) (8215/1048576) (by norm_num) hx26
  have hc26 : (-8340358621/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8252630067/10000000000) := cos_encl2 _ (7647/2048) (isub (-8340358621/10000000000) (-8252630067/10000000000) (imul_py (-8296621653/10000000000) (-1659273407/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-5467121/1250000000) (5467121/1250000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-5647657233/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-2758743613/5000000000) := sin_encl2 _ (7647/2048) (iadd (-5647657233/10000000000) (-2758743613/5000000000) (imul_py (-2791328947/5000000000) (-1116497313/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-64999339/10000000000) (64999339/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-24915177/156250000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1557843043/10000000000) := imul_px (-24915177/156250000) (-1557843043/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1349701/12500000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-16273939/156250000) := imul_px (-1349701/12500000) (-16273939/156250000) hp26 hs26 (by norm_num)
  have hS26 : (-32196118849/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31303543089/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1687432049/625000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (27938385463/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp332 rp333 h1 h2
  have hx27 : (1976363/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1984469/524288) := imul_nn (1976363/524288) (1984469/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (967/256) (4053/524288) (by norm_num) hx27
  have hc27 : (-4046080793/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-8000116709/10000000000) := cos_encl2 _ (967/256) (isub (-4046080793/5000000000) (-8000116709/10000000000) (imul_py (-50289121/62500000) (-1609203787/2000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-22951113/5000000000) (22951113/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1200004363/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-587544143/1000000000) := sin_encl2 _ (967/256) (iadd (-1200004363/2000000000) (-587544143/1000000000) (imul_py (-1187564067/2000000000) (-593764291/1000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-1555037/250000000) (1555037/250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-379437763/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-370322623/2500000000) := imul_px (-379437763/2500000000) (-370322623/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-1125353137/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-108788857/1000000000) := imul_px (-1125353137/10000000000) (-108788857/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33713869901/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32784833581/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (25873559647/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (26850496893/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp334 rp335 h1 h2
  have hx28 : (3995983/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4012721/1048576) := imul_nn (3995983/1048576) (4012721/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7821/2048) (8369/1048576) (by norm_num) hx28
  have hc28 : (-7842973539/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1548538939/2000000000) := cos_encl2 _ (7821/2048) (isub (-7842973539/10000000000) (-1548538939/2000000000) (imul_py (-7792958223/10000000000) (-7792710011/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-12503829/2500000000) (12503829/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-791095021/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6204164691/10000000000) := sin_encl2 _ (7821/2048) (iadd (-791095021/1250000000) (-6204164691/10000000000) (imul_py (-6266562227/10000000000) (-783295329/1250000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-62197941/10000000000) (62197941/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-722048217/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1407193683/10000000000) := imul_px (-722048217/5000000000) (-1407193683/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1165290173/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1127574017/10000000000) := imul_px (-1165290173/10000000000) (-1127574017/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-7031593267/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-267125213/78125000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (12354134737/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (6430730719/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp336 rp337 h1 h2
  have hx29 : (4038427/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4055269/1048576) := imul_nn (4038427/1048576) (4055269/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (247/64) (8421/1048576) (by norm_num) hx29
  have hc29 : (-948185263/1250000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3739799153/5000000000) := cos_encl2 _ (247/64) (isub (-948185263/1250000000) (-3739799153/5000000000) (imul_py (-7532661661/10000000000) (-7532418749/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-52820443/10000000000) (52820443/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-6637652061/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3258225993/5000000000) := sin_encl2 _ (247/64) (iadd (-6637652061/10000000000) (-3258225993/5000000000) (imul_py (-6577158073/10000000000) (-3288472987/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-15123497/2500000000) (15123497/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1372017319/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1335184953/10000000000) := imul_px (-1372017319/10000000000) (-1335184953/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-240115881/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-145406683/1250000000) := imul_px (-240115881/2000000000) (-145406683/1250000000) hp29 hs29 (by norm_num)
  have hS29 : (-18264991827/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35527212217/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (23507690069/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (6139917353/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp338 rp339 h1 h2
  have hx30 : (1019697/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1023951/262144) := imul_nn (1019697/262144) (1023951/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7983/2048) (2127/262144) (by norm_num) hx30
  have hc30 : (-1832273957/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7217489443/10000000000) := cos_encl2 _ (7983/2048) (isub (-1832273957/2500000000) (-7217489443/10000000000) (imul_py (-7273412347/10000000000) (-1818293231/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-55683481/10000000000) (55683481/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3460887657/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1700879623/2500000000) := sin_encl2 _ (7983/2048) (iadd (-3460887657/5000000000) (-1700879623/2500000000) (imul_py (-428922491/625000000) (-137250679/200000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-29507729/5000000000) (29507729/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-130301713/1000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-253247461/2000000000) := imul_px (-130301713/1000000000) (-253247461/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-307650221/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-596805093/5000000000) := imul_px (-307650221/2500000000) (-596805093/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2364562549/625000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-18396724761/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (4455417837/2000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (11683029613/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp340 rp341 h1 h2
  have hx31 : (2059075/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2067645/524288) := imul_nn (2059075/524288) (2067645/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (2015/512) (4285/524288) (by norm_num) hx31
  have hc31 : (-706859337/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3475895509/5000000000) := cos_encl2 _ (2015/512) (isub (-706859337/1000000000) (-3475895509/5000000000) (imul_py (-7010309263/10000000000) (-56080601/80000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-58284107/10000000000) (58284107/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7188603899/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5526387/7812500) := sin_encl2 _ (2015/512) (iadd (-7188603899/10000000000) (-5526387/7812500) (imul_py (-7131308719/10000000000) (-356553527/500000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-2864759/500000000) (2864759/500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1235951043/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-74958119/625000000) := imul_px (-1235951043/10000000000) (-74958119/625000000) hp31 hc31 (by norm_num)
  have hi31 : (-314233753/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-305093691/2500000000) := imul_px (-314233753/2500000000) (-305093691/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-39068951827/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-18996389713/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (21020154173/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (11072842231/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp342 rp343 h1 h2
  have hx32 : (4156487/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4173753/1048576) := imul_nn (4156487/1048576) (4173753/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8135/2048) (8633/1048576) (by norm_num) hx32
  have hc32 : (-340264871/500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6683496103/10000000000) := cos_encl2 _ (8135/2048) (isub (-340264871/500000000) (-6683496103/10000000000) (imul_py (-3372255527/5000000000) (-6744282469/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-30393183/5000000000) (30393183/5000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1859680797/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-7327416887/10000000000) := sin_encl2 _ (8135/2048) (iadd (-1859680797/2500000000) (-7327416887/10000000000) (imul_py (-7383195153/10000000000) (-3691472461/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-11105607/2000000000) (11105607/2000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-234176611/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-22689231/200000000) := imul_px (-234176611/2000000000) (-22689231/200000000) hp32 hc32 (by norm_num)
  have hi32 : (-1279866903/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-621880569/5000000000) := imul_px (-1279866903/10000000000) (-621880569/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-20119917441/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-2445452561/625000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (1974028727/1000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (5225480831/2500000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp344 rp345 h1 h2
  have hx33 : (4193389/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4210579/1048576) := imul_nn (4193389/1048576) (4210579/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8207/2048) (8595/1048576) (by norm_num) hx33
  have hc33 : (-1635814021/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-256727569/400000000) := cos_encl2 _ (8207/2048) (isub (-1635814021/2500000000) (-256727569/400000000) (imul_py (-3240415757/5000000000) (-1296122759/2000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-6242457/1000000000) (6242457/1000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-1533763621/2000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-3781158851/5000000000) := sin_encl2 _ (8207/2048) (iadd (-1533763621/2000000000) (-3781158851/5000000000) (imul_py (-304627833/400000000) (-3807719991/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-1328057/250000000) (1328057/250000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1108342407/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-26810199/250000000) := imul_px (-1108342407/10000000000) (-26810199/250000000) hp33 hc33 (by norm_num)
  have hi33 : (-649498981/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-126357909/1000000000) := imul_px (-649498981/5000000000) (-126357909/1000000000) hp33 hs33 (by norm_num)
  have hS33 : (-41348177289/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-5024956117/1250000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (4610322327/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (9819172117/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (1226795927/625000000) (2035105601/1000000000) hM hS33 (by norm_num)
  have e2 := imul_nn (10546112323/5000000000) (22553410957/10000000000) hT hI33 (by norm_num)
  have e3 := icmul (-36575299431/10000000000) (-884736567/250000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (4145660047/10000000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (7515004287/10000000000) := iadd (4145660047/10000000000) (7515004287/10000000000) (iadd (20360479739/5000000000) (42904466967/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11871449339/2500000000) (-4597834847/1000000000) hT hS33 (by norm_num)
  have f2 := imul_py (-9665747553/10000000000) (-4502267897/5000000000) hM hI33 (by norm_num)
  have f3 := icmul (-21433466373/5000000000) (-4169810997/1000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (402106051/1250000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (6554331829/10000000000) := isub (402106051/1250000000) (6554331829/10000000000) (isub (-19240630781/5000000000) (-36312600917/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4145660047/10000000000)^2 ≤ PRe 33 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (402106051/1250000000)^2 ≤ PIm 33 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 33 σ t (65/128) (131/256) (147/128) (1420921/8388608) (4145660047/10000000000) (402106051/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨27, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp346 rp347 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (152906913/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (615347487/1250000000) := imul_nn (152906913/312500000) (615347487/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (62281851/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1002450887/2000000000) := imul_nn (62281851/125000000) (1002450887/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (465406913/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1865347487/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (62281851/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1002450887/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp348 rp349 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (862340483/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1761835511/10000000000) := imul_nn (862340483/5000000000) (1761835511/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2698649693/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (217204313/400000000) := imul_nn (2698649693/5000000000) (217204313/400000000) hp3 hs3 (by norm_num)
  have hS3 : (8308851091/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16684615407/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5189923733/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (522118113/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp350 rp351 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-52545353/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-72303141/10000000000) := imul_px (-52545353/5000000000) (-72303141/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2445871157/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4918918939/10000000000) := imul_nn (2445871157/5000000000) (4918918939/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4128152869/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8306156133/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (763579489/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15361281199/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp352 rp353 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-300949799/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-116322807/1000000000) := imul_px (-300949799/2500000000) (-116322807/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (838760143/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4229621303/10000000000) := imul_nn (838760143/2000000000) (4229621303/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (382720307/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3862271049/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3893078099/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9795451251/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp354 rp355 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1871893813/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1827972033/10000000000) := imul_px (-1871893813/10000000000) (-1827972033/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3507689419/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3548649879/10000000000) := imul_nn (3507689419/10000000000) (3548649879/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13436918467/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13621112163/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11486539957/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23139552381/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp356 rp357 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-17786597/78125000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1115866289/5000000000) := imul_px (-17786597/78125000) (-1115866289/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1443772341/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2931226283/10000000000) := imul_nn (1443772341/5000000000) (2931226283/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11160234051/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2277875917/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6465156149/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3258847333/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp358 rp359 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-629191957/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2473121331/10000000000) := imul_px (-629191957/2500000000) (-2473121331/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (146330773/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2385168623/10000000000) := imul_nn (146330773/625000000) (2385168623/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8643466223/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4458129127/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7050479241/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28455947287/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp360 rp361 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2647365069/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-520946339/2000000000) := imul_px (-2647365069/10000000000) (-520946339/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (233342751/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (955432463/5000000000) := imul_nn (233342751/1250000000) (955432463/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2998050577/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6311526559/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7517164743/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30366812213/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp362 rp363 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1352975547/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-666321529/2500000000) := imul_px (-1352975547/5000000000) (-666321529/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (181758687/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (748666169/5000000000) := imul_nn (181758687/1250000000) (748666169/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (164507503/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3646240443/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7880682117/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31864144551/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp364 rp365 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-678492693/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2675731229/10000000000) := imul_px (-678492693/2500000000) (-2675731229/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (274533371/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1139823369/10000000000) := imul_nn (274533371/2500000000) (1139823369/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (72022411/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (485254607/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (63712621/19531250) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (412549599/125000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp366 rp367 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-16805843/62500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1326608929/5000000000) := imul_px (-16805843/62500000) (-1326608929/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (98394467/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (827234577/10000000000) := imul_nn (98394467/1250000000) (827234577/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-264094449/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-420677161/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4176002211/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33831202497/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp368 rp369 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-659986357/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-325863333/1250000000) := imul_px (-659986357/2500000000) (-325863333/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (518673033/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (556765629/10000000000) := imul_nn (518673033/10000000000) (556765629/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-237635051/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1072403827/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33926690721/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17193984063/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp370 rp371 h1 h2
  have hx14 : (3164639/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3178017/1048576) := imul_nn (3164639/1048576) (3178017/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3097/1024) (6689/1048576) (by norm_num) hx14
  have hc14 : (-621180143/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9923764459/10000000000) := cos_encl2 _ (3097/1024) (isub (-621180143/625000000) (-9923764459/10000000000) (imul_py (-993142441/1000000000) (-9931222337/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-3728939/5000000000) (3728939/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (552864271/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232459977/10000000000) := sin_encl2 _ (3097/1024) (iadd (552864271/5000000000) (1232459977/10000000000) (imul_nn (233816473/2000000000) (584553077/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63353823/10000000000) (63353823/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2575387343/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2545094879/10000000000) := imul_px (-2575387343/10000000000) (-2545094879/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (141790147/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (159679013/5000000000) := imul_nn (141790147/5000000000) (159679013/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7328088363/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6834710187/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6842054203/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4338415769/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp372 rp373 h1 h2
  have hx15 : (811861/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (815275/262144) := imul_nn (811861/262144) (815275/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1589/512) (1707/262144) (by norm_num) hx15
  have hc15 : (-1999046087/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9990060859/10000000000) := cos_encl2 _ (1589/512) (isub (-1999046087/2000000000) (-9990060859/10000000000) (imul_py (-1249093947/1250000000) (-4996269859/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2478859/10000000000) (2478859/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (315600527/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (89149593/2000000000) := sin_encl2 _ (1589/512) (iadd (315600527/10000000000) (89149593/2000000000) (imul_nn (38067021/1000000000) (190339141/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-65069683/10000000000) (65069683/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-5000289/20000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2472554377/10000000000) := imul_px (-5000289/20000000) (-2472554377/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (39055791/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (27874153/2500000000) := imul_nn (39055791/5000000000) (27874153/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-9828232863/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2326816141/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34288382597/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8704705691/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp374 rp375 h1 h2
  have hx16 : (1662595/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1669501/524288) := imul_nn (1662595/524288) (1669501/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1627/512) (3453/524288) (by norm_num) hx16
  have hc16 : (-4997924697/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4995436523/5000000000) := cos_encl2 _ (1627/512) (isub (-4997924697/5000000000) (-4995436523/5000000000) (imul_py (-9993469591/10000000000) (-9993252849/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-2379803/10000000000) (2379803/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-427156277/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-295512961/10000000000) := sin_encl2 _ (1627/512) (iadd (-427156277/10000000000) (-295512961/10000000000) (imul_py (-180669269/5000000000) (-3613307/100000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65817739/10000000000) (65817739/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2419074037/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2391821849/10000000000) := imul_px (-2419074037/10000000000) (-2391821849/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-103375173/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-14149201/2000000000) := imul_px (-103375173/10000000000) (-14149201/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-122473069/100000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11699086413/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (534140741/156250000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (34748076759/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp376 rp377 h1 h2
  have hx17 : (212361/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (213239/65536) := imul_nn (212361/65536) (213239/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3325/1024) (439/65536) (by norm_num) hx17
  have hc17 : (-1990295263/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-62107177/62500000) := cos_encl2 _ (3325/1024) (isub (-1990295263/2000000000) (-62107177/62500000) (imul_py (-9944423873/10000000000) (-4972100381/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3526221/5000000000) (3526221/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1119435653/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-986184427/10000000000) := sin_encl2 _ (3325/1024) (iadd (-1119435653/10000000000) (-986184427/10000000000) (imul_py (-1052821851/10000000000) (-1052798229/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33306901/5000000000) (33306901/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2334769453/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2305744701/10000000000) := imul_px (-2334769453/10000000000) (-2305744701/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-65659207/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-7150849/312500000) := imul_px (-65659207/2500000000) (-7150849/312500000) hp17 hs17 (by norm_num)
  have hS17 : (-14582076353/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7002415557/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (8480592649/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (34519249591/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp378 rp379 h1 h2
  have hx18 : (216635/65536) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (217541/65536) := imul_nn (216635/65536) (217541/65536) hT hL18 (by norm_num)
  have hd18 := dtrig _ (53/16) (453/65536) (by norm_num) hx18
  have hc18 : (-2466516157/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4921158521/5000000000) := cos_encl2 _ (53/16) (isub (-2466516157/2500000000) (-4921158521/5000000000) (imul_py (-9854308543/10000000000) (-9854073127/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2351217/2000000000) (2351217/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-442220181/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-51019049/312500000) := sin_encl2 _ (53/16) (iadd (-442220181/2500000000) (-51019049/312500000) (imul_py (-850382731/5000000000) (-170072483/1000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34057631/5000000000) (34057631/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2248007721/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2217416089/10000000000) := imul_px (-2248007721/10000000000) (-2217416089/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-403043937/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-91954331/2500000000) := imul_px (-403043937/10000000000) (-91954331/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-8415042037/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16222247203/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33519326659/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (34151432267/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp380 rp381 h1 h2
  have hx19 : (3531099/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3545765/1048576) := imul_nn (3531099/1048576) (3545765/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6911/2048) (7333/1048576) (by norm_num) hx19
  have hc19 : (-4873054749/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9713587903/10000000000) := cos_encl2 _ (6911/2048) (isub (-4873054749/5000000000) (-9713587903/10000000000) (imul_py (-1945993533/2000000000) (-1216216217/1250000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-16141833/10000000000) (16141833/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1188115981/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-280010809/1250000000) := sin_encl2 _ (6911/2048) (iadd (-1188115981/5000000000) (-280010809/1250000000) (imul_py (-2308187439/10000000000) (-461626199/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68044523/10000000000) (68044523/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2160077661/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1064123547/5000000000) := imul_px (-2160077661/10000000000) (-1064123547/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-10533117/200000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-245401471/5000000000) := imul_px (-10533117/200000000) (-245401471/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-3798032347/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18350494297/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (32992670809/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1346425173/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp382 rp383 h1 h2
  have hx20 : (449101/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (450995/131072) := imul_nn (449101/131072) (450995/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (879/256) (947/131072) (by norm_num) hx20
  have hc20 : (-9597496049/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-477782439/500000000) := cos_encl2 _ (879/256) (isub (-9597496049/10000000000) (-477782439/500000000) (imul_py (-4788348697/5000000000) (-1915289487/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-4159731/2000000000) (4159731/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2947883887/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-280942477/1000000000) := sin_encl2 _ (879/256) (iadd (-2947883887/10000000000) (-280942477/1000000000) (imul_py (-2878691897/10000000000) (-71965419/250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-6919199/1000000000) (6919199/1000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2072033649/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-254874441/1250000000) := imul_px (-2072033649/10000000000) (-254874441/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-636427937/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-599478347/10000000000) := imul_px (-636427937/10000000000) (-599478347/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2632774423/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-815579593/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (4044530359/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (16530575489/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp384 rp385 h1 h2
  have hx21 : (3651217/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3666287/1048576) := imul_nn (3651217/1048576) (3666287/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3573/1024) (7535/1048576) (by norm_num) hx21
  have hc21 : (-4713095189/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9376982151/10000000000) := cos_encl2 _ (3573/1024) (isub (-4713095189/5000000000) (-9376982151/10000000000) (imul_py (-2350426909/2500000000) (-9401464893/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-12241371/5000000000) (12241371/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1737297979/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-3339387851/10000000000) := sin_encl2 _ (3573/1024) (iadd (-1737297979/5000000000) (-3339387851/10000000000) (imul_py (-212939743/625000000) (-3406947921/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6756007/1000000000) (6756007/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1984870451/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1951162387/10000000000) := imul_px (-1984870451/10000000000) (-1951162387/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-365822383/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-694859803/10000000000) := imul_px (-365822383/5000000000) (-694859803/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-4609413167/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5585163053/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (15812299053/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1294651647/400000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp386 rp387 h1 h2
  have hx22 : (926703/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (930577/262144) := imul_nn (926703/262144) (930577/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7255/2048) (1937/262144) (by norm_num) hx22
  have hc22 : (-2308995949/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9178062847/10000000000) := cos_encl2 _ (7255/2048) (isub (-2308995949/2500000000) (-9178062847/10000000000) (imul_py (-2301787249/2500000000) (-9206897647/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-72087/25000000) (72087/25000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3970391463/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1917110209/5000000000) := sin_encl2 _ (7255/2048) (iadd (-3970391463/10000000000) (-1917110209/5000000000) (imul_py (-3902359207/10000000000) (-1951126337/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-265751/39062500) (265751/39062500) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-949534111/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-93225341/500000000) := imul_px (-949534111/5000000000) (-93225341/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-204094237/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-778914923/10000000000) := imul_px (-204094237/2500000000) (-778914923/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-24946134057/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-3025644879/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (15404110579/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (7896844063/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp388 rp389 h1 h2
  have hx23 : (3760425/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3776215/1048576) := imul_nn (3760425/1048576) (3776215/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (115/32) (7895/1048576) (by norm_num) hx23
  have hc23 : (-902796223/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8961915533/10000000000) := cos_encl2 _ (115/32) (isub (-902796223/1000000000) (-8961915533/10000000000) (imul_py (-2248766591/2500000000) (-8994811399/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-16447933/5000000000) (16447933/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-88735943/200000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-268826309/625000000) := sin_encl2 _ (115/32) (iadd (-88735943/200000000) (-268826309/625000000) (imul_py (-546133871/1250000000) (-2184473563/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-33863091/5000000000) (33863091/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-90727377/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1779342797/10000000000) := imul_px (-90727377/500000000) (-1779342797/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-27867513/312500000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-426992783/5000000000) := imul_px (-27867513/312500000) (-426992783/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-26760681597/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-25984501829/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (14958230371/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (15366695343/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp390 rp391 h1 h2
  have hx24 : (3811467/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3827573/1048576) := imul_nn (3811467/1048576) (3827573/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1865/512) (8053/1048576) (by norm_num) hx24
  have hc24 : (-2201995687/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4366976049/5000000000) := cos_encl2 _ (1865/512) (isub (-2201995687/2500000000) (-4366976049/5000000000) (imul_py (-8771096757/10000000000) (-8770838089/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-36885991/10000000000) (36885991/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4870262873/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-591924781/1250000000) := sin_encl2 _ (1865/512) (iadd (-4870262873/10000000000) (-591924781/1250000000) (imul_py (-2401450691/5000000000) (-4802759739/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-67361491/10000000000) (67361491/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-108262191/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1696442023/10000000000) := imul_px (-108262191/625000000) (-1696442023/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-95779539/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-919781617/10000000000) := imul_px (-95779539/1000000000) (-919781617/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28492876653/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-6920235963/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (3619833169/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (29813609069/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp392 rp393 h1 h2
  have hx25 : (482509/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (484531/131072) := imul_nn (482509/131072) (484531/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7555/2048) (1011/131072) (by norm_num) hx25
  have hc25 : (-8579094587/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-531159587/625000000) := cos_encl2 _ (7555/2048) (isub (-8579094587/10000000000) (-531159587/625000000) (imul_py (-8538950997/10000000000) (-4269348491/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-4014359/1000000000) (4014359/1000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-527031519/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-128460827/250000000) := sin_encl2 _ (7555/2048) (iadd (-527031519/1000000000) (-128460827/250000000) (imul_py (-2602225773/5000000000) (-1301074181/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-16465911/2500000000) (16465911/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-826151519/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-101021061/625000000) := imul_px (-826151519/5000000000) (-101021061/625000000) hp25 hc25 (by norm_num)
  have hi25 : (-12688049/125000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-488638419/5000000000) := imul_px (-12688049/125000000) (-488638419/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30145179691/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-7324320207/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (3492952679/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (28836332231/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp394 rp395 h1 h2
  have hx26 : (3907049/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3923479/1048576) := imul_nn (3907049/1048576) (3923479/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7647/2048) (8215/1048576) (by norm_num) hx26
  have hc26 : (-8340358621/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8252630067/10000000000) := cos_encl2 _ (7647/2048) (isub (-8340358621/10000000000) (-8252630067/10000000000) (imul_py (-8296621653/10000000000) (-1659273407/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-5467121/1250000000) (5467121/1250000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-5647657233/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-2758743613/5000000000) := sin_encl2 _ (7647/2048) (iadd (-5647657233/10000000000) (-2758743613/5000000000) (imul_py (-2791328947/5000000000) (-1116497313/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-64999339/10000000000) (64999339/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-787202993/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1538141661/10000000000) := imul_px (-787202993/5000000000) (-1538141661/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-533052939/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-25709007/250000000) := imul_px (-533052939/5000000000) (-25709007/250000000) hp26 hs26 (by norm_num)
  have hS26 : (-31719585677/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-30835422489/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (13438757777/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (27807971951/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp396 rp397 h1 h2
  have hx27 : (1976363/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1984469/524288) := imul_nn (1976363/524288) (1984469/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (967/256) (4053/524288) (by norm_num) hx27
  have hc27 : (-4046080793/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-8000116709/10000000000) := cos_encl2 _ (967/256) (isub (-4046080793/5000000000) (-8000116709/10000000000) (imul_py (-50289121/62500000) (-1609203787/2000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-22951113/5000000000) (22951113/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1200004363/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-587544143/1000000000) := sin_encl2 _ (967/256) (iadd (-1200004363/2000000000) (-587544143/1000000000) (imul_py (-1187564067/2000000000) (-593764291/1000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-1555037/250000000) (1555037/250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-749167903/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1462342137/10000000000) := imul_px (-749167903/5000000000) (-1462342137/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-111095749/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1073972529/10000000000) := imul_px (-111095749/1000000000) (-1073972529/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33217921483/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16148882313/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1610409879/625000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (13366999711/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_nx (782211487/500000000) (648787529/400000000) hM hS27 (by norm_num)
  have e2 := imul_nn (5894100157/2000000000) (15351163731/5000000000) hT hI27 (by norm_num)
  have e3 := icmul (-20227533381/5000000000) (-39483237699/10000000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (4659663763/10000000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (1859694497/2500000000) := iadd (4659663763/10000000000) (1859694497/2500000000) (iadd (1804589221/400000000) (46922015687/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2384294169/625000000) (-3694056829/1000000000) hT hS27 (by norm_num)
  have f2 := imul_py (-203964229/156250000) (-6240338281/5000000000) hM hI27 (by norm_num)
  have f3 := icmul (-2999585223/1000000000) (-28997258283/10000000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (3329228141/10000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (1527248649/2500000000) := isub (3329228141/10000000000) (1527248649/2500000000) (isub (-12834015071/5000000000) (-11943428817/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4659663763/10000000000)^2 ≤ PRe 27 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3329228141/10000000000)^2 ≤ PIm 27 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 27 σ t (131/256) (33/64) (147/128) (3106451/16777216) (4659663763/10000000000) (3329228141/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨35, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp282 rp283 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt232.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt232.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt232.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt232.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (977655639/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4919825067/10000000000) := imul_nn (977655639/2000000000) (4919825067/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5012025589/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (201738337/400000000) := imul_nn (5012025589/10000000000) (201738337/400000000) hp2 hs2 (by norm_num)
  have hS2 : (2977655639/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14919825067/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5012025589/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (201738337/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp284 rp285 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt233.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt233.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt233.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt233.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (426475199/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1742472059/10000000000) := imul_nn (426475199/2500000000) (1742472059/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2714578569/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (21335089/39062500) := imul_nn (2714578569/5000000000) (21335089/39062500) hp3 hs3 (by norm_num)
  have hS3 : (16594178991/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8331148563/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10441182727/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10505241209/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp286 rp287 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt234.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt234.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt234.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt234.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-137359651/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-25901977/2500000000) := imul_px (-137359651/10000000000) (-25901977/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2458764541/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4945072597/10000000000) := imul_nn (2458764541/5000000000) (4945072597/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (822840967/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8279344609/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15358711809/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7725156903/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp288 rp289 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt235.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt235.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt235.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt235.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-310510711/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-37560299/312500000) := imul_px (-310510711/2500000000) (-37560299/312500000) hp5 hc5 (by norm_num)
  have hi5 : (842288449/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2123716469/5000000000) := imul_nn (842288449/2000000000) (2123716469/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (950923531/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (307135193/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9785077027/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2462218343/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp290 rp291 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt236.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt236.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt236.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt236.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1914154597/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1870550431/10000000000) := imul_px (-1914154597/10000000000) (-1870550431/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1758426507/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (222367317/625000000) := imul_nn (1758426507/5000000000) (222367317/625000000) hp6 hs6 (by norm_num)
  have hS6 : (13300621899/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13486209219/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5771751767/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2906952977/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp292 rp293 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt237.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt237.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt237.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt237.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-92828091/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1138154903/5000000000) := imul_px (-92828091/400000000) (-1138154903/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2888688781/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (293208483/1000000000) := imul_nn (2888688781/10000000000) (293208483/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1372489953/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11209899413/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25975695849/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13093854323/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp294 rp295 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt238.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt238.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt238.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt238.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-256045473/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1258211037/5000000000) := imul_px (-256045473/1000000000) (-1258211037/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1167825969/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (595001543/2500000000) := imul_nn (1167825969/5000000000) (595001543/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (4209732447/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8693477339/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28311347787/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14283857409/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp296 rp297 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt239.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt239.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt239.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt239.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-672400879/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-33081913/125000000) := imul_px (-672400879/2500000000) (-33081913/125000000) hp9 hc9 (by norm_num)
  have hi9 : (1855467119/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (76007459/400000000) := imul_nn (1855467119/10000000000) (76007459/400000000) hp9 hs9 (by norm_num)
  have hS9 : (2864930689/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6046924299/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15083407453/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30467901293/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp298 rp299 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt240.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt240.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt240.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt240.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1373034747/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1352685859/5000000000) := imul_px (-1373034747/5000000000) (-1352685859/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1438195851/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1481481831/10000000000) := imul_nn (1438195851/10000000000) (1481481831/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (745947971/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3341552581/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31605010757/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7987345781/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp300 rp301 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt241.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt241.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt241.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt241.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1375957269/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2713531303/10000000000) := imul_px (-1375957269/5000000000) (-2713531303/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1077893893/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (223977127/2000000000) := imul_nn (1077893893/10000000000) (223977127/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (115938673/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (314010639/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (653658093/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33069268759/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp302 rp303 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt242.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt242.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt242.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt242.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-272400543/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-13441087/50000000) := imul_px (-272400543/1000000000) (-13441087/50000000) hp12 hc12 (by norm_num)
  have hi12 : (47786509/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (402436163/5000000000) := imul_nn (47786509/625000000) (402436163/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-623032021/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1030098061/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16723744397/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6774828217/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp304 rp305 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt243.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt243.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt243.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt243.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-534539123/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-659963449/2500000000) := imul_px (-534539123/2000000000) (-659963449/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (246059731/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (529372319/10000000000) := imul_nn (246059731/5000000000) (529372319/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5164823699/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2350024959/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (530306379/156250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8600878351/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp306 rp307 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt244.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt244.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt244.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt244.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2605522447/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-64383293/250000000) := imul_px (-2605522447/10000000000) (-64383293/250000000) hp14 hc14 (by norm_num)
  have hi14 : (12698087/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (14474809/500000000) := imul_nn (12698087/500000000) (14474809/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-3885173073/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3637690819/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8548392499/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2168313099/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp308 rp309 h1 h2
  have hx15 : (1630379/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1637205/524288) := imul_nn (1630379/524288) (1637205/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3191/1024) (3413/524288) (by norm_num) hx15
  have hc15 : (-9998431133/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-249872877/250000000) := cos_encl2 _ (3191/1024) (isub (-9998431133/10000000000) (-249872877/250000000) (imul_py (-1249597377/1250000000) (-9996567197/10000000000) pt245.1 hd15.1 (by norm_num)) (imul_px (-1652117/10000000000) (1652117/10000000000) pt245.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (188707689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1275467/40000000) := sin_encl2 _ (3191/1024) (iadd (188707689/10000000000) (1275467/40000000) (imul_nn (25378453/1000000000) (253789909/10000000000) pt245.2 hd15.1 (by norm_num)) (imul_nx (-65076841/10000000000) (65076841/10000000000) pt245.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-252754129/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2500062639/10000000000) := imul_px (-252754129/1000000000) (-2500062639/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (23601053/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (40303767/5000000000) := imul_nn (23601053/5000000000) (40303767/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2574471859/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9775444277/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (17120386051/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17386808559/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp310 rp311 h1 h2
  have hx16 : (1669185/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1676223/524288) := imul_nn (1669185/524288) (1676223/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3267/1024) (3519/524288) (by norm_num) hx16
  have hc16 : (-9991353711/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4992287743/5000000000) := cos_encl2 _ (3267/1024) (isub (-9991353711/10000000000) (-4992287743/5000000000) (imul_py (-9988077091/10000000000) (-4993926053/5000000000) pt246.1 hd16.1 (by norm_num)) (imul_nx (-163831/500000000) (163831/500000000) pt246.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-138803951/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-21056283/500000000) := sin_encl2 _ (3267/1024) (iadd (-138803951/2500000000) (-21056283/500000000) (imul_py (-488176231/10000000000) (-488165233/10000000000) pt246.2 hd16.1 (by norm_num)) (imul_nx (-67039573/10000000000) (67039573/10000000000) pt246.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2444316263/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1208171343/5000000000) := imul_px (-2444316263/10000000000) (-1208171343/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-27165949/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-10191559/1000000000) := imul_px (-27165949/2000000000) (-10191559/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12742203699/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12191786963/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (34104942357/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (4333962691/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp312 rp313 h1 h2
  have hx17 : (1705749/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1712875/524288) := imul_nn (1705749/524288) (1712875/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6677/2048) (3563/524288) (by norm_num) hx17
  have hc17 : (-2484431319/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4960702819/5000000000) := cos_encl2 _ (6677/2048) (isub (-2484431319/2500000000) (-4960702819/5000000000) (imul_py (-4964840053/5000000000) (-1241181351/1250000000) pt247.1 hd17.1 (by norm_num)) (imul_nx (-804517/1000000000) (804517/1000000000) pt247.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-39103461/312500000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1116321519/10000000000) := sin_encl2 _ (6677/2048) (iadd (-39103461/312500000) (-1116321519/10000000000) (imul_py (-236765961/2000000000) (-591901233/5000000000) pt247.2 hd17.1 (by norm_num)) (imul_nx (-67480947/10000000000) (67480947/10000000000) pt247.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-73671577/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2327711451/10000000000) := imul_px (-73671577/312500000) (-2327711451/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-2319093/78125000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-26190587/1000000000) := imul_px (-2319093/78125000) (-26190587/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15099694163/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7259749207/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33808098453/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (17204897829/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp314 rp315 h1 h2
  have hx18 : (1740313/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1747431/524288) := imul_nn (1740313/524288) (1747431/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1703/512) (3559/524288) (by norm_num) hx18
  have hc18 : (-393703773/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9817450473/10000000000) := cos_encl2 _ (1703/512) (isub (-393703773/400000000) (-9817450473/10000000000) (imul_py (-2457533911/2500000000) (-4914954577/5000000000) pt248.1 hd18.1 (by norm_num)) (imul_nx (-12458681/10000000000) (12458681/10000000000) pt248.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-475514661/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-442139361/2500000000) := sin_encl2 _ (1703/512) (iadd (-475514661/2500000000) (-442139361/2500000000) (imul_py (-458832297/2500000000) (-18352869/100000000) pt248.2 hd18.1 (by norm_num)) (imul_nx (-4170591/625000000) (4170591/625000000) pt248.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2268124119/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2236927937/10000000000) := imul_px (-2268124119/10000000000) (-2236927937/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-438309753/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-402969749/10000000000) := imul_px (-438309753/10000000000) (-402969749/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8683909141/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16756426351/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (333697887/100000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (34006825909/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp316 rp317 h1 h2
  have hx19 : (3545299/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3560237/1048576) := imul_nn (3545299/1048576) (3560237/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6939/2048) (7469/1048576) (by norm_num) hx19
  have hc19 : (-2428722309/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9679868847/10000000000) := cos_encl2 _ (6939/2048) (isub (-2428722309/2500000000) (-9679868847/10000000000) (imul_py (-303046939/312500000) (-1939451207/2000000000) pt249.1 hd19.1 (by norm_num)) (imul_nx (-4346797/2500000000) (4346797/2500000000) pt249.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2510069721/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2371857307/10000000000) := sin_encl2 _ (6939/2048) (iadd (-2510069721/10000000000) (-2371857307/10000000000) (imul_py (-2440994477/10000000000) (-2440932551/10000000000) pt249.2 hd19.1 (by norm_num)) (imul_nx (-17268811/2500000000) (17268811/2500000000) pt249.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2178066107/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1072696769/5000000000) := imul_px (-2178066107/10000000000) (-1072696769/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-140688629/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-262842783/5000000000) := imul_px (-140688629/2500000000) (-262842783/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19545884389/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18901819889/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4100879273/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (33481140343/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp318 rp319 h1 h2
  have hx20 : (1803591/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1811129/524288) := imul_nn (1803591/524288) (1811129/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1765/512) (3769/524288) (by norm_num) hx20
  have hc20 : (-9558080087/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9514566453/10000000000) := cos_encl2 _ (1765/512) (isub (-9558080087/10000000000) (-9514566453/10000000000) (imul_py (-9536446479/10000000000) (-9536200061/10000000000) pt250.1 hd20.1 (by norm_num)) (imul_nx (-2704201/1250000000) (2704201/1250000000) pt250.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3077905767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-58814337/200000000) := sin_encl2 _ (1765/512) (iadd (-3077905767/10000000000) (-58814337/200000000) (imul_py (-3009350189/10000000000) (-752318107/2500000000) pt250.2 hd20.1 (by norm_num)) (imul_nx (-34277789/5000000000) (34277789/5000000000) pt250.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1043906713/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-12838293/62500000) := imul_px (-1043906713/5000000000) (-12838293/62500000) hp20 hc20 (by norm_num)
  have hi20 : (-4202003/62500000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-126975949/2000000000) := imul_px (-4202003/62500000) (-126975949/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4326739563/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20955946769/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (4016839213/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (16423130299/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp320 rp321 h1 h2
  have hx21 : (916487/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (920313/262144) := imul_nn (916487/262144) (920313/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7175/2048) (1913/262144) (by norm_num) hx21
  have hc21 : (-375134177/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1865288323/2000000000) := cos_encl2 _ (7175/2048) (isub (-375134177/400000000) (-1865288323/2000000000) (imul_py (-1870504507/2000000000) (-1870454701/2000000000) pt251.1 hd21.1 (by norm_num)) (imul_nx (-2583189/1000000000) (2583189/1000000000) pt251.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-451008713/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-867868771/2500000000) := sin_encl2 _ (7175/2048) (iadd (-451008713/1250000000) (-867868771/2500000000) (imul_py (-1769909761/5000000000) (-1769862633/5000000000) pt251.2 hd21.1 (by norm_num)) (imul_nx (-34125091/5000000000) (34125091/5000000000) pt251.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-499605737/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-4909659/25000000) := imul_px (-499605737/2500000000) (-4909659/25000000) hp21 hc21 (by norm_num)
  have hi21 : (-768839497/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-91373321/1250000000) := imul_px (-768839497/10000000000) (-91373321/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-23632120763/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22919810369/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (31365874207/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (3211527403/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp322 rp323 h1 h2
  have hx22 : (3722307/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3737533/1048576) := imul_nn (3722307/1048576) (3737533/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7285/2048) (7613/1048576) (by norm_num) hx22
  have hc22 : (-143411067/156250000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2279862531/2500000000) := cos_encl2 _ (7285/2048) (isub (-143411067/156250000) (-2279862531/2500000000) (imul_py (-9148999773/10000000000) (-9148758639/10000000000) pt252.1 hd22.1 (by norm_num)) (imul_nx (-5861703/2000000000) (5861703/2000000000) pt252.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-16412923/40000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1985137487/5000000000) := sin_encl2 _ (7285/2048) (iadd (-16412923/40000000) (-1985137487/5000000000) (imul_py (-201840303/500000000) (-252293729/625000000) pt252.2 hd22.1 (by norm_num)) (imul_nx (-6642469/1000000000) (6642469/1000000000) pt252.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-477533677/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-58597009/312500000) := imul_px (-477533677/2500000000) (-58597009/312500000) hp22 hc22 (by norm_num)
  have hi22 : (-21348497/250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-816351811/10000000000) := imul_px (-21348497/250000000) (-816351811/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25542255471/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24794914657/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (30511934327/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (31298922219/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp324 rp325 h1 h2
  have hx23 : (3775837/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3791523/1048576) := imul_nn (3775837/1048576) (3791523/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3695/1024) (7843/1048576) (by norm_num) hx23
  have hc23 : (-8963764747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4448096267/5000000000) := cos_encl2 _ (3695/1024) (isub (-8963764747/10000000000) (-4448096267/5000000000) (imul_py (-8930103541/10000000000) (-446492687/500000000) pt253.1 hd23.1 (by norm_num)) (imul_nx (-16830603/5000000000) (16830603/5000000000) pt253.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1141788847/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-886688217/2000000000) := sin_encl2 _ (3695/1024) (iadd (-1141788847/2500000000) (-886688217/2000000000) (imul_py (-4500361181/10000000000) (-1125058823/2500000000) pt253.2 hd23.1 (by norm_num)) (imul_nx (-66794207/10000000000) (66794207/10000000000) pt253.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-455961747/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1788060243/10000000000) := imul_px (-455961747/2500000000) (-1788060243/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-929273897/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-111385569/1250000000) := imul_px (-929273897/10000000000) (-111385569/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (-27366102459/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-265829749/100000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (2958266043/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (30407837667/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp326 rp327 h1 h2
  have hx24 : (1913525/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1921355/524288) := imul_nn (1913525/524288) (1921355/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3745/1024) (3915/524288) (by norm_num) hx24
  have hc24 : (-8736623349/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2165685151/2500000000) := cos_encl2 _ (3745/1024) (isub (-8736623349/10000000000) (-2165685151/2500000000) (imul_py (-8699803253/10000000000) (-86995607/100000000) pt254.1 hd24.1 (by norm_num)) (imul_nx (-287657/78125000) (287657/78125000) pt254.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4995828143/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4865763111/10000000000) := sin_encl2 _ (3745/1024) (iadd (-4995828143/10000000000) (-4865763111/10000000000) (imul_py (-1232716091/2500000000) (-493072689/1000000000) pt254.2 hd24.1 (by norm_num)) (imul_nx (-64963779/10000000000) (64963779/10000000000) pt254.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-347924867/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-170362887/1000000000) := imul_px (-347924867/2000000000) (-170362887/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (-994762377/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-956909007/10000000000) := imul_px (-994762377/10000000000) (-956909007/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14552863397/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-2828660377/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (28587898053/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (1472546433/500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp328 rp329 h1 h2
  have hx25 : (3875995/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3892069/1048576) := imul_nn (3875995/1048576) (3892069/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3793/1024) (8037/1048576) (by norm_num) hx25
  have hc25 : (-1700014801/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4209036239/5000000000) := cos_encl2 _ (3793/1024) (isub (-1700014801/2000000000) (-4209036239/5000000000) (imul_py (-8459197481/10000000000) (-4229474501/5000000000) pt255.1 hd25.1 (by norm_num)) (imul_nx (-10219131/2500000000) (10219131/2500000000) pt255.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-674742393/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2634054199/5000000000) := sin_encl2 _ (3793/1024) (iadd (-674742393/1250000000) (-2634054199/5000000000) (imul_py (-2666551049/5000000000) (-1333236361/2500000000) pt255.2 hd25.1 (by norm_num)) (imul_nx (-32418523/5000000000) (32418523/5000000000) pt255.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1657798091/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-405322061/2500000000) := imul_px (-1657798091/10000000000) (-405322061/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (-1052778271/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1014617329/10000000000) := imul_px (-1052778271/10000000000) (-1014617329/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-6152704977/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-14953946007/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (13767559891/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (28436311331/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp330 rp331 h1 h2
  have hx26 : (1961739/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1969909/524288) := imul_nn (1961739/524288) (1969909/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7679/2048) (4085/524288) (by norm_num) hx26
  have hc26 : (-8252885509/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8163632177/10000000000) := cos_encl2 _ (7679/2048) (isub (-8252885509/10000000000) (-8163632177/10000000000) (imul_py (-4104191711/5000000000) (-1026016783/1250000000) pt256.1 hd26.1 (by norm_num)) (imul_nx (-44502087/10000000000) (44502087/10000000000) pt256.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-2887780823/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5647476721/10000000000) := sin_encl2 _ (7679/2048) (iadd (-2887780823/5000000000) (-5647476721/10000000000) (imul_py (-5711605869/10000000000) (-2855716249/5000000000) pt256.2 hd26.1 (by norm_num)) (imul_nx (-63955777/10000000000) (63955777/10000000000) pt256.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1577847573/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-61641719/400000000) := imul_px (-1577847573/10000000000) (-61641719/400000000) hp26 hc26 (by norm_num)
  have hi26 : (-110421451/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1066070119/10000000000) := imul_px (-110421451/1000000000) (-1066070119/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16170686229/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31448934989/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (3303863159/1250000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (6842560303/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp332 rp333 h1 h2
  have hx27 : (3968925/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3985507/1048576) := imul_nn (3968925/1048576) (3985507/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (971/256) (8291/1048576) (by norm_num) hx27
  have hc27 : (-1600088129/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7904315767/10000000000) := cos_encl2 _ (971/256) (isub (-1600088129/2000000000) (-7904315767/10000000000) (imul_py (-7952502503/10000000000) (-7952253909/10000000000) pt257.1 hd27.1 (by norm_num)) (imul_nx (-23969071/5000000000) (23969071/5000000000) pt257.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6125692957/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-599974393/1000000000) := sin_encl2 _ (971/256) (iadd (-6125692957/10000000000) (-599974393/1000000000) (imul_py (-1212562641/2000000000) (-3031311841/5000000000) pt257.2 hd27.1 (by norm_num)) (imul_nx (-7859969/1250000000) (7859969/1250000000) pt257.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-37513701/250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1463552123/10000000000) := imul_px (-37513701/250000000) (-1463552123/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1148923787/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-138863031/1250000000) := imul_px (-1148923787/10000000000) (-138863031/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (-16920960249/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-4114060889/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (5056396297/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (6564834241/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp334 rp335 h1 h2
  have hx28 : (1003093/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1007275/262144) := imul_nn (1003093/262144) (1007275/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7853/2048) (2091/262144) (by norm_num) hx28
  have hc28 : (-7745046459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7642900577/10000000000) := cos_encl2 _ (7853/2048) (isub (-7745046459/10000000000) (-7642900577/10000000000) (imul_py (-7694095903/10000000000) (-7693851133/10000000000) pt258.1 hd28.1 (by norm_num)) (imul_nx (-12737639/2500000000) (12737639/2500000000) pt258.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3224464751/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-632598189/1000000000) := sin_encl2 _ (7853/2048) (iadd (-3224464751/5000000000) (-632598189/1000000000) (imul_py (-6387557299/10000000000) (-6387354093/10000000000) pt258.2 hd28.1 (by norm_num)) (imul_nx (-61372203/10000000000) (61372203/10000000000) pt258.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1426065499/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-173632079/1250000000) := imul_px (-1426065499/10000000000) (-173632079/1250000000) hp28 hc28 (by norm_num)
  have hi28 : (-148427061/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1149713647/10000000000) := imul_px (-148427061/1250000000) (-1149713647/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35267985997/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-535961621/156250000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (24094564997/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (25109623317/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp336 rp337 h1 h2
  have hx29 : (2027467/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2035765/524288) := imul_nn (2027467/524288) (2035765/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (31/8) (4149/524288) (by norm_num) hx29
  have hc29 : (-3740976101/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7375771681/10000000000) := cos_encl2 _ (31/8) (isub (-3740976101/5000000000) (-7375771681/10000000000) (imul_py (-1857244563/2500000000) (-7428745631/10000000000) pt259.1 hd29.1 (by norm_num)) (imul_nx (-1059479/200000000) (1059479/200000000) pt259.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1688209537/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6635048769/10000000000) := sin_encl2 _ (31/8) (iadd (-1688209537/2500000000) (-6635048769/10000000000) (imul_py (-6694048263/10000000000) (-3346919327/5000000000) pt259.2 hd29.1 (by norm_num)) (imul_nx (-11757977/2000000000) (11757977/2000000000) pt259.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1353291441/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-329162709/2500000000) := imul_px (-1353291441/10000000000) (-329162709/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-610706793/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-236884841/2000000000) := imul_px (-610706793/5000000000) (-236884841/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-18310638719/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-1780909729/500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (22873151411/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2990649889/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp338 rp339 h1 h2
  have hx30 : (4095803/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4112581/1048576) := imul_nn (4095803/1048576) (4112581/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (501/128) (8389/1048576) (by norm_num) hx30
  have hc30 : (-1443545291/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3552913517/5000000000) := cos_encl2 _ (501/128) (isub (-1443545291/2000000000) (-3552913517/5000000000) (imul_py (-3580945673/5000000000) (-7161662143/10000000000) pt260.1 hd30.1 (by norm_num)) (imul_nx (-55835109/10000000000) (55835109/10000000000) pt260.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1759090059/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3460770633/5000000000) := sin_encl2 _ (501/128) (iadd (-1759090059/2500000000) (-3460770633/5000000000) (imul_py (-6979062427/10000000000) (-279153563/400000000) pt260.2 hd30.1 (by norm_num)) (imul_nx (-57297809/10000000000) (57297809/10000000000) pt260.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-320804279/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1246647237/10000000000) := imul_px (-320804279/2500000000) (-1246647237/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1250972581/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1214316117/10000000000) := imul_px (-1250972581/10000000000) (-1214316117/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-18952247277/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-36864841817/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (2162217883/1000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4542176599/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp340 rp341 h1 h2
  have hx31 : (4135063/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4152169/1048576) := imul_nn (4135063/1048576) (4152169/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8093/2048) (8553/1048576) (by norm_num) hx31
  have hc31 : (-6953577683/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3417591881/5000000000) := cos_encl2 _ (8093/2048) (isub (-6953577683/10000000000) (-3417591881/5000000000) (imul_py (-6894495401/10000000000) (-1723566511/2500000000) pt261.1 hd31.1 (by norm_num)) (imul_nx (-29541141/5000000000) (29541141/5000000000) pt261.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1459914803/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7186859337/10000000000) := sin_encl2 _ (8093/2048) (iadd (-1459914803/2000000000) (-7186859337/10000000000) (imul_py (-7243337157/10000000000) (-1448619239/2000000000) pt261.2 hd31.1 (by norm_num)) (imul_nx (-28118429/5000000000) (28118429/5000000000) pt261.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1215840429/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-36850397/312500000) := imul_px (-1215840429/10000000000) (-36850397/312500000) hp31 hc31 (by norm_num)
  have hi31 : (-638169127/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-309971031/2500000000) := imul_px (-638169127/5000000000) (-309971031/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-39120334983/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38044054521/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (317903759/156250000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (21470998871/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp342 rp343 h1 h2
  have hx32 : (2086737/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2095279/524288) := imul_nn (2086737/524288) (2095279/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (1021/256) (4271/524288) (by norm_num) hx32
  have hc32 : (-1671424059/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6563430259/10000000000) := cos_encl2 _ (1021/256) (isub (-1671424059/2500000000) (-6563430259/10000000000) (imul_py (-1324934631/2000000000) (-331222667/500000000) pt262.1 hd32.1 (by norm_num)) (imul_nx (-61023081/10000000000) (61023081/10000000000) pt262.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7544874679/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1859173289/2500000000) := sin_encl2 _ (1021/256) (iadd (-7544874679/10000000000) (-1859173289/2500000000) (imul_py (-1872727049/2500000000) (-7490659639/10000000000) pt262.2 hd32.1 (by norm_num)) (imul_nx (-53966483/10000000000) (53966483/10000000000) pt262.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-287576279/2500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-557040743/5000000000) := imul_px (-287576279/2500000000) (-557040743/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1298130761/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1262309773/10000000000) := imul_px (-1298130761/10000000000) (-1262309773/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40270640099/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-39158136007/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (3809541963/2000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (10104344549/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp344 rp345 h1 h2
  have hx33 : (2105289/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2114103/524288) := imul_nn (2105289/524288) (2114103/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8241/2048) (4407/524288) (by norm_num) hx33
  have hc33 : (-320921123/500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-6288376673/10000000000) := cos_encl2 _ (8241/2048) (isub (-320921123/500000000) (-6288376673/10000000000) (imul_py (-1270702359/2000000000) (-3176643669/5000000000) pt263.1 hd33.1 (by norm_num)) (imul_nx (-12982133/2000000000) (12982133/2000000000) pt263.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-777563897/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1533710983/2000000000) := sin_encl2 _ (8241/2048) (iadd (-777563897/1000000000) (-1533710983/2000000000) (imul_py (-1930558337/2500000000) (-7721960537/10000000000) pt263.2 hd33.1 (by norm_num)) (imul_nx (-26702811/5000000000) (26702811/5000000000) pt263.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-33974913/312500000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-32834929/312500000) := imul_px (-33974913/312500000) (-32834929/312500000) hp33 hc33 (by norm_num)
  have hi33 : (-658546013/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-640665073/5000000000) := imul_px (-658546013/5000000000) (-640665073/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-8271567463/2000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-8041770747/2000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (17730617789/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (2365919869/1250000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp398 rp399 h1 h2
  have hx34 : (4246527/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4263937/1048576) := imul_nn (4246527/1048576) (4263937/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8311/2048) (8705/1048576) (by norm_num) hx34
  have hc34 : (-6151781729/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-6019826103/10000000000) := cos_encl2 _ (8311/2048) (isub (-6151781729/10000000000) (-6019826103/10000000000) (imul_py (-243436351/400000000) (-6085699057/10000000000) pt264.1 hd34.1 (by norm_num)) (imul_nx (-32936477/5000000000) (32936477/5000000000) pt264.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7985365403/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-246376399/312500000) := sin_encl2 _ (8311/2048) (iadd (-7985365403/10000000000) (-246376399/312500000) (imul_py (-7934841801/10000000000) (-793456837/1000000000) pt264.2 hd34.1 (by norm_num)) (imul_nx (-25261801/5000000000) (25261801/5000000000) pt264.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-513176917/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-247649307/2500000000) := imul_px (-513176917/5000000000) (-247649307/2500000000) hp34 hc34 (by norm_num)
  have hi34 : (-333066531/2500000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1297365199/10000000000) := imul_px (-333066531/2500000000) (-1297365199/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42384191149/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41199450963/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (3279670333/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (17629993753/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp400 rp401 h1 h2
  have hx35 : (4281185/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4298911/1048576) := imul_nn (4281185/1048576) (4298911/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8379/2048) (8863/1048576) (by norm_num) hx35
  have hc35 : (-735985067/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5750194087/10000000000) := cos_encl2 _ (8379/2048) (isub (-735985067/1250000000) (-5750194087/10000000000) (imul_py (-5819141247/10000000000) (-45460417/78125000) pt265.1 hd35.1 (by norm_num)) (imul_nx (-68739289/10000000000) (68739289/10000000000) pt265.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-63919439/78125000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2020756521/2500000000) := sin_encl2 _ (8379/2048) (iadd (-63919439/78125000) (-2020756521/2500000000) (imul_py (-1016562799/1250000000) (-2033052971/2500000000) pt265.2 hd35.1 (by norm_num)) (imul_nx (-245929/50000000) (245929/50000000) pt265.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-967970961/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-58268463/625000000) := imul_px (-967970961/10000000000) (-58268463/625000000) hp35 hc35 (by norm_num)
  have hi35 : (-269014853/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-131052413/1000000000) := imul_px (-269014853/2000000000) (-131052413/1000000000) hp35 hs35 (by norm_num)
  have hS35 : (-4335216211/1000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-42131746371/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (75266387/50000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (16319469623/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have e1 := imul_nx (10286070891/5000000000) (21337392289/10000000000) hM hS35 (by norm_num)
  have e2 := imul_nn (2160968533/1250000000) (1881838841/1000000000) hT hI35 (by norm_num)
  have e3 := icmul (-6775796727/2000000000) (-407879241/125000000) (((35:ℕ)):ℝ) (by positivity) hr35 (by norm_num)
  have hPR : (3980906411/10000000000) ≤ PRe 35 σ t ∧ PRe 35 σ t ≤ (7525441419/10000000000) := iadd (3980906411/10000000000) (7525441419/10000000000) (iadd (18929945023/5000000000) (40155780699/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-24995230967/5000000000) (-1512052421/312500000) hT hS35 (by norm_num)
  have f2 := imul_py (-2008059739/2500000000) (-1470046621/2000000000) hM hI35 (by norm_num)
  have f3 := icmul (-1883103971/400000000) (-917366891/200000000) (((35:ℕ)):ℝ) (by positivity) hi35 (by norm_num)
  have hPI : (3228115721/10000000000) ≤ PIm 35 σ t ∧ PIm 35 σ t ≤ (6724160759/10000000000) := isub (3228115721/10000000000) (6724160759/10000000000) (isub (-42640228829/10000000000) (-10088359629/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3980906411/10000000000)^2 ≤ PRe 35 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3228115721/10000000000)^2 ≤ PIm 35 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 35 σ t (65/128) (131/256) (369/320) (344773/2097152) (3980906411/10000000000) (3228115721/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp35.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨28, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp346 rp347 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt232.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt232.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt232.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt232.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4875060623/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (613315289/1250000000) := imul_nn (4875060623/10000000000) (613315289/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4998473413/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (78590959/156250000) := imul_nn (4998473413/10000000000) (78590959/156250000) hp2 hs2 (by norm_num)
  have hS2 : (14875060623/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1863315289/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4998473413/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (78590959/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp348 rp349 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt233.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt233.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt233.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt233.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (339719129/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (433752581/2500000000) := imul_nn (339719129/2000000000) (433752581/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5405907949/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5438393957/10000000000) := imul_nn (5405907949/10000000000) (5438393957/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4143414067/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4160383159/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5202190681/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10468215333/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp350 rp351 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt234.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt234.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt234.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt234.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-136617819/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-103048369/10000000000) := imul_px (-136617819/10000000000) (-103048369/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4890971751/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2459182977/5000000000) := imul_nn (4890971751/10000000000) (2459182977/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16437038449/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16538484267/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15295353113/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15386581287/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp352 rp353 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt235.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt235.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt235.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt235.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1234258757/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-119439687/1000000000) := imul_px (-1234258757/10000000000) (-119439687/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (2092524209/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2110406789/5000000000) := imul_nn (2092524209/5000000000) (2110406789/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3800694923/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15344087397/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19480401531/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3921478973/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp354 rp355 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt236.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt236.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt236.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt236.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1900804103/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1857504173/10000000000) := imul_px (-1900804103/10000000000) (-1857504173/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3492324529/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3533062243/10000000000) := imul_nn (3492324529/10000000000) (3533062243/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13301975589/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1685822903/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1148636303/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5785114277/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp356 rp357 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt237.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt237.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt237.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt237.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2303128837/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2259072833/10000000000) := imul_px (-2303128837/10000000000) (-2259072833/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (179175917/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2909881719/10000000000) := imul_nn (179175917/625000000) (2909881719/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (343713961/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11227510391/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6459885183/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26050338827/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp358 rp359 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt238.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt238.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt238.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt238.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1269870483/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1248032267/5000000000) := imul_px (-1269870483/5000000000) (-1248032267/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1158378403/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1180376107/5000000000) := imul_nn (1158378403/5000000000) (1180376107/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (4229552893/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8731445857/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14078148769/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28411091041/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp360 rp361 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt239.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt239.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt239.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt239.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2666617831/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-81997969/312500000) := imul_px (-2666617831/10000000000) (-81997969/312500000) hp9 hc9 (by norm_num)
  have hi9 : (459902471/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (941973623/5000000000) := imul_nn (459902471/2500000000) (941973623/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1158497591/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6107510849/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14997953711/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30295038287/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp362 rp363 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt240.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt240.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt240.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt240.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1360740553/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2681147307/10000000000) := imul_px (-1360740553/5000000000) (-2681147307/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1425317973/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (734108299/5000000000) := imul_nn (1425317973/10000000000) (734108299/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3071006849/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1713181771/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6284245079/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6352650977/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp364 rp365 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt241.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt241.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt241.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt241.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2726258631/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2688232933/10000000000) := imul_px (-2726258631/10000000000) (-2688232933/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (533922321/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (55472251/500000000) := imul_nn (533922321/5000000000) (55472251/500000000) hp11 hs11 (by norm_num)
  have hS11 : (172374109/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (738130609/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32489070037/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6574539981/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp366 rp367 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt242.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt242.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt242.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt242.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2697692399/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1331124957/5000000000) := imul_px (-2697692399/10000000000) (-1331124957/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (757198459/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (398548757/5000000000) := imul_nn (757198459/10000000000) (398548757/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2352944181/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-384823861/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2077891781/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33669797419/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp368 rp369 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt243.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt243.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt243.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt243.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2646050407/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2613536383/10000000000) := imul_px (-2646050407/10000000000) (-2613536383/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (487213391/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (524094787/10000000000) := imul_nn (487213391/10000000000) (524094787/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1249748647/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-567206961/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33733481887/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17096946103/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp370 rp371 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt244.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt244.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt244.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt244.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-644700121/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-637229987/2500000000) := imul_px (-644700121/2500000000) (-637229987/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (25135719/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (286527137/10000000000) := imul_nn (25135719/1000000000) (286527137/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-14800381/19531250) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1771643909/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33984839077/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34480419343/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp372 rp373 h1 h2
  have hx15 : (1630379/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1637205/524288) := imul_nn (1630379/524288) (1637205/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3191/1024) (3413/524288) (by norm_num) hx15
  have hc15 : (-9998431133/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-249872877/250000000) := cos_encl2 _ (3191/1024) (isub (-9998431133/10000000000) (-249872877/250000000) (imul_py (-1249597377/1250000000) (-9996567197/10000000000) pt245.1 hd15.1 (by norm_num)) (imul_px (-1652117/10000000000) (1652117/10000000000) pt245.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (188707689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1275467/40000000) := sin_encl2 _ (3191/1024) (iadd (188707689/10000000000) (1275467/40000000) (imul_nn (25378453/1000000000) (253789909/10000000000) pt245.2 hd15.1 (by norm_num)) (imul_nx (-65076841/10000000000) (65076841/10000000000) pt245.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1250472551/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2473755803/10000000000) := imul_px (-1250472551/5000000000) (-2473755803/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (46705423/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (79759337/10000000000) := imul_nn (46705423/10000000000) (79759337/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5039370087/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9560331439/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (68063089/20000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (864004467/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp374 rp375 h1 h2
  have hx16 : (1669185/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1676223/524288) := imul_nn (1669185/524288) (1676223/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3267/1024) (3519/524288) (by norm_num) hx16
  have hc16 : (-9991353711/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4992287743/5000000000) := cos_encl2 _ (3267/1024) (isub (-9991353711/10000000000) (-4992287743/5000000000) (imul_py (-9988077091/10000000000) (-4993926053/5000000000) pt246.1 hd16.1 (by norm_num)) (imul_nx (-163831/500000000) (163831/500000000) pt246.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-138803951/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-21056283/500000000) := sin_encl2 _ (3267/1024) (iadd (-138803951/2500000000) (-21056283/500000000) (imul_py (-488176231/10000000000) (-488165233/10000000000) pt246.2 hd16.1 (by norm_num)) (imul_nx (-67039573/10000000000) (67039573/10000000000) pt246.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2417986047/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2390314209/10000000000) := imul_px (-2417986047/10000000000) (-2390314209/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-16795823/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-100817771/10000000000) := imul_px (-16795823/1250000000) (-100817771/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12496726221/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-746915353/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8474294479/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (34459360909/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp376 rp377 h1 h2
  have hx17 : (1705749/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1712875/524288) := imul_nn (1705749/524288) (1712875/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6677/2048) (3563/524288) (by norm_num) hx17
  have hc17 : (-2484431319/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4960702819/5000000000) := cos_encl2 _ (6677/2048) (isub (-2484431319/2500000000) (-4960702819/5000000000) (imul_py (-4964840053/5000000000) (-1241181351/1250000000) pt247.1 hd17.1 (by norm_num)) (imul_nx (-804517/1000000000) (804517/1000000000) pt247.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-39103461/312500000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1116321519/10000000000) := sin_encl2 _ (6677/2048) (iadd (-39103461/312500000) (-1116321519/10000000000) (imul_py (-236765961/2000000000) (-591901233/5000000000) pt247.2 hd17.1 (by norm_num)) (imul_nx (-67480947/10000000000) (67480947/10000000000) pt247.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2331543247/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1151045941/5000000000) := imul_px (-2331543247/10000000000) (-1151045941/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-58715351/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-259023247/10000000000) := imul_px (-58715351/2000000000) (-259023247/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3707067367/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1425273753/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33603601161/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (17100168831/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp378 rp379 h1 h2
  have hx18 : (1740313/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1747431/524288) := imul_nn (1740313/524288) (1747431/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1703/512) (3559/524288) (by norm_num) hx18
  have hc18 : (-393703773/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9817450473/10000000000) := cos_encl2 _ (1703/512) (isub (-393703773/400000000) (-9817450473/10000000000) (imul_py (-2457533911/2500000000) (-4914954577/5000000000) pt248.1 hd18.1 (by norm_num)) (imul_nx (-12458681/10000000000) (12458681/10000000000) pt248.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-475514661/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-442139361/2500000000) := sin_encl2 _ (1703/512) (iadd (-475514661/2500000000) (-442139361/2500000000) (imul_py (-458832297/2500000000) (-18352869/100000000) pt248.2 hd18.1 (by norm_num)) (imul_nx (-4170591/625000000) (4170591/625000000) pt248.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1121329977/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2211813797/10000000000) := imul_px (-1121329977/5000000000) (-2211813797/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-216694431/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-19922279/500000000) := imul_px (-216694431/5000000000) (-19922279/500000000) hp18 hs18 (by norm_num)
  have hS18 : (-8535464711/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16464551327/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33170212299/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16900946041/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp380 rp381 h1 h2
  have hx19 : (3545299/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3560237/1048576) := imul_nn (3545299/1048576) (3560237/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6939/2048) (7469/1048576) (by norm_num) hx19
  have hc19 : (-2428722309/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9679868847/10000000000) := cos_encl2 _ (6939/2048) (isub (-2428722309/2500000000) (-9679868847/10000000000) (imul_py (-303046939/312500000) (-1939451207/2000000000) pt249.1 hd19.1 (by norm_num)) (imul_nx (-4346797/2500000000) (4346797/2500000000) pt249.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2510069721/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2371857307/10000000000) := sin_encl2 _ (6939/2048) (iadd (-2510069721/10000000000) (-2371857307/10000000000) (imul_py (-2440994477/10000000000) (-2440932551/10000000000) pt249.2 hd19.1 (by norm_num)) (imul_nx (-17268811/2500000000) (17268811/2500000000) pt249.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2153158163/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2120859249/10000000000) := imul_px (-2153158163/10000000000) (-2120859249/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-139079741/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-129918483/2500000000) := imul_px (-139079741/2500000000) (-129918483/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-3844817517/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1161588161/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (6522778667/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (665644363/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp382 rp383 h1 h2
  have hx20 : (1803591/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1811129/524288) := imul_nn (1803591/524288) (1811129/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1765/512) (3769/524288) (by norm_num) hx20
  have hc20 : (-9558080087/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9514566453/10000000000) := cos_encl2 _ (1765/512) (isub (-9558080087/10000000000) (-9514566453/10000000000) (imul_py (-9536446479/10000000000) (-9536200061/10000000000) pt250.1 hd20.1 (by norm_num)) (imul_nx (-2704201/1250000000) (2704201/1250000000) pt250.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3077905767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-58814337/200000000) := sin_encl2 _ (1765/512) (iadd (-3077905767/10000000000) (-58814337/200000000) (imul_py (-3009350189/10000000000) (-752318107/2500000000) pt250.2 hd20.1 (by norm_num)) (imul_nx (-34277789/5000000000) (34277789/5000000000) pt250.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-515881003/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2030229333/10000000000) := imul_px (-515881003/2500000000) (-2030229333/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-66449877/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-125498721/2000000000) := imul_px (-66449877/1000000000) (-125498721/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21287611597/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20615639909/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (6389878913/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (6530944909/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp384 rp385 h1 h2
  have hx21 : (916487/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (920313/262144) := imul_nn (916487/262144) (920313/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7175/2048) (1913/262144) (by norm_num) hx21
  have hc21 : (-375134177/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1865288323/2000000000) := cos_encl2 _ (7175/2048) (isub (-375134177/400000000) (-1865288323/2000000000) (imul_py (-1870504507/2000000000) (-1870454701/2000000000) pt251.1 hd21.1 (by norm_num)) (imul_nx (-2583189/1000000000) (2583189/1000000000) pt251.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-451008713/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-867868771/2500000000) := sin_encl2 _ (7175/2048) (iadd (-451008713/1250000000) (-867868771/2500000000) (imul_py (-1769909761/5000000000) (-1769862633/5000000000) pt251.2 hd21.1 (by norm_num)) (imul_nx (-34125091/5000000000) (34125091/5000000000) pt251.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1974797647/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-242580739/1250000000) := imul_px (-1974797647/10000000000) (-242580739/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-379875149/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-722344513/10000000000) := imul_px (-379875149/5000000000) (-722344513/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-5815602311/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22556285821/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (31189644267/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (249471719/78125000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp386 rp387 h1 h2
  have hx22 : (3722307/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3737533/1048576) := imul_nn (3722307/1048576) (3737533/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7285/2048) (7613/1048576) (by norm_num) hx22
  have hc22 : (-143411067/156250000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2279862531/2500000000) := cos_encl2 _ (7285/2048) (isub (-143411067/156250000) (-2279862531/2500000000) (imul_py (-9148999773/10000000000) (-9148758639/10000000000) pt252.1 hd22.1 (by norm_num)) (imul_nx (-5861703/2000000000) (5861703/2000000000) pt252.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-16412923/40000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1985137487/5000000000) := sin_encl2 _ (7285/2048) (iadd (-16412923/40000000) (-1985137487/5000000000) (imul_py (-201840303/500000000) (-252293729/625000000) pt252.2 hd22.1 (by norm_num)) (imul_nx (-6642469/1000000000) (6642469/1000000000) pt252.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1887209201/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1852599751/10000000000) := imul_px (-1887209201/10000000000) (-1852599751/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-421845431/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-806554159/10000000000) := imul_px (-421845431/5000000000) (-806554159/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-5029923689/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-6102221393/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6069190681/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (31125825873/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp388 rp389 h1 h2
  have hx23 : (3775837/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3791523/1048576) := imul_nn (3775837/1048576) (3791523/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3695/1024) (7843/1048576) (by norm_num) hx23
  have hc23 : (-8963764747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4448096267/5000000000) := cos_encl2 _ (3695/1024) (isub (-8963764747/10000000000) (-4448096267/5000000000) (imul_py (-8930103541/10000000000) (-446492687/500000000) pt253.1 hd23.1 (by norm_num)) (imul_nx (-16830603/5000000000) (16830603/5000000000) pt253.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1141788847/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-886688217/2000000000) := sin_encl2 _ (3695/1024) (iadd (-1141788847/2500000000) (-886688217/2000000000) (imul_py (-4500361181/10000000000) (-1125058823/2500000000) pt253.2 hd23.1 (by norm_num)) (imul_nx (-66794207/10000000000) (66794207/10000000000) pt253.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-450411091/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-176629383/1000000000) := imul_px (-450411091/2500000000) (-176629383/1000000000) hp23 hc23 (by norm_num)
  have hi23 : (-91796137/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-880237203/10000000000) := imul_px (-91796137/1000000000) (-880237203/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-26951262809/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13087589701/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (5885598407/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (3024558867/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp390 rp391 h1 h2
  have hx24 : (1913525/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1921355/524288) := imul_nn (1913525/524288) (1921355/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3745/1024) (3915/524288) (by norm_num) hx24
  have hc24 : (-8736623349/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2165685151/2500000000) := cos_encl2 _ (3745/1024) (isub (-8736623349/10000000000) (-2165685151/2500000000) (imul_py (-8699803253/10000000000) (-86995607/100000000) pt254.1 hd24.1 (by norm_num)) (imul_nx (-287657/78125000) (287657/78125000) pt254.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4995828143/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4865763111/10000000000) := sin_encl2 _ (3745/1024) (iadd (-4995828143/10000000000) (-4865763111/10000000000) (imul_py (-1232716091/2500000000) (-493072689/1000000000) pt254.2 hd24.1 (by norm_num)) (imul_nx (-64963779/10000000000) (64963779/10000000000) pt254.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1718161377/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-336522047/2000000000) := imul_px (-1718161377/10000000000) (-336522047/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-982489301/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-472551539/5000000000) := imul_px (-982489301/10000000000) (-472551539/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14334712093/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-27857789637/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (14222751367/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (3662560699/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp392 rp393 h1 h2
  have hx25 : (3875995/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3892069/1048576) := imul_nn (3875995/1048576) (3892069/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3793/1024) (8037/1048576) (by norm_num) hx25
  have hc25 : (-1700014801/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4209036239/5000000000) := cos_encl2 _ (3793/1024) (isub (-1700014801/2000000000) (-4209036239/5000000000) (imul_py (-8459197481/10000000000) (-4229474501/5000000000) pt255.1 hd25.1 (by norm_num)) (imul_nx (-10219131/2500000000) (10219131/2500000000) pt255.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-674742393/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2634054199/5000000000) := sin_encl2 _ (3793/1024) (iadd (-674742393/1250000000) (-2634054199/5000000000) (imul_py (-2666551049/5000000000) (-1333236361/2500000000) pt255.2 hd25.1 (by norm_num)) (imul_nx (-32418523/5000000000) (32418523/5000000000) pt255.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-409270989/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1601030339/10000000000) := imul_px (-409270989/2500000000) (-1601030339/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1039623839/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-500969871/5000000000) := imul_px (-1039623839/10000000000) (-500969871/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-15153254071/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-3682352497/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (5481175779/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (565970917/200000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp394 rp395 h1 h2
  have hx26 : (1961739/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1969909/524288) := imul_nn (1961739/524288) (1969909/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7679/2048) (4085/524288) (by norm_num) hx26
  have hc26 : (-8252885509/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8163632177/10000000000) := cos_encl2 _ (7679/2048) (isub (-8252885509/10000000000) (-8163632177/10000000000) (imul_py (-4104191711/5000000000) (-1026016783/1250000000) pt256.1 hd26.1 (by norm_num)) (imul_nx (-44502087/10000000000) (44502087/10000000000) pt256.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-2887780823/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5647476721/10000000000) := sin_encl2 _ (7679/2048) (iadd (-2887780823/5000000000) (-5647476721/10000000000) (imul_py (-5711605869/10000000000) (-2855716249/5000000000) pt256.2 hd26.1 (by norm_num)) (imul_nx (-63955777/10000000000) (63955777/10000000000) pt256.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1557893723/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1521554057/10000000000) := imul_px (-1557893723/10000000000) (-1521554057/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1090250341/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1052587981/10000000000) := imul_px (-1090250341/10000000000) (-1052587981/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-6372880373/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-30980374033/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (13157814277/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (27245957869/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp396 rp397 h1 h2
  have hx27 : (3968925/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3985507/1048576) := imul_nn (3968925/1048576) (3985507/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (971/256) (8291/1048576) (by norm_num) hx27
  have hc27 : (-1600088129/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7904315767/10000000000) := cos_encl2 _ (971/256) (isub (-1600088129/2000000000) (-7904315767/10000000000) (imul_py (-7952502503/10000000000) (-7952253909/10000000000) pt257.1 hd27.1 (by norm_num)) (imul_nx (-23969071/5000000000) (23969071/5000000000) pt257.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6125692957/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-599974393/1000000000) := sin_encl2 _ (971/256) (iadd (-6125692957/10000000000) (-599974393/1000000000) (imul_py (-1212562641/2000000000) (-3031311841/5000000000) pt257.2 hd27.1 (by norm_num)) (imul_nx (-7859969/1250000000) (7859969/1250000000) pt257.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1481352857/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-722415337/5000000000) := imul_px (-1481352857/10000000000) (-722415337/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1134226621/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-274173449/2500000000) := imul_px (-1134226621/10000000000) (-274173449/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-16672877361/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32425204707/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (25181401933/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (26149264073/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp402 rp403 h1 h2
  have hx28 : (1003093/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1007275/262144) := imul_nn (1003093/262144) (1007275/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7853/2048) (2091/262144) (by norm_num) hx28
  have hc28 : (-7745046459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7642900577/10000000000) := cos_encl2 _ (7853/2048) (isub (-7745046459/10000000000) (-7642900577/10000000000) (imul_py (-7694095903/10000000000) (-7693851133/10000000000) pt258.1 hd28.1 (by norm_num)) (imul_nx (-12737639/2500000000) (12737639/2500000000) pt258.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3224464751/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-632598189/1000000000) := sin_encl2 _ (7853/2048) (iadd (-3224464751/5000000000) (-632598189/1000000000) (imul_py (-6387557299/10000000000) (-6387354093/10000000000) pt258.2 hd28.1 (by norm_num)) (imul_nx (-61372203/10000000000) (61372203/10000000000) pt258.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1407623413/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-137109329/1000000000) := imul_px (-1407623413/10000000000) (-137109329/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (-586030323/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-2269691/20000000) := imul_px (-586030323/5000000000) (-2269691/20000000) hp28 hs28 (by norm_num)
  have hS28 : (-6950675627/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-33796297997/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (24009341287/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (25014418573/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_nx (8185040921/5000000000) (8484711459/5000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (6893306971/2500000000) (28844751417/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-9853363891/2500000000) (-959765303/250000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (2264927081/5000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (1484712443/2000000000) := iadd (2264927081/5000000000) (1484712443/2000000000) (iadd (21971654863/5000000000) (9162834867/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-20037494581/5000000000) (-1940646799/500000000) hT hS28 (by norm_num)
  have f2 := imul_py (-12214071569/10000000000) (-2325904937/2000000000) hM hI28 (by norm_num)
  have f3 := icmul (-4102212261/1250000000) (-15887837/5000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (3330209523/10000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (6218833677/10000000000) := isub (3330209523/10000000000) (6218833677/10000000000) (isub (-28445464477/10000000000) (-26598864411/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2264927081/5000000000)^2 ≤ PRe 28 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3330209523/10000000000)^2 ≤ PIm 28 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 28 σ t (131/256) (33/64) (369/320) (3049175/16777216) (2264927081/5000000000) (3330209523/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (183/160) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (147/128) with g2 | g2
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
    rcases le_total t (147/128) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (183/160) ≤ |s.im| → |s.im| ≤ (369/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c65
end EM

#print axioms EM.RB_T120_c65.zeta_ne_zero_rect
