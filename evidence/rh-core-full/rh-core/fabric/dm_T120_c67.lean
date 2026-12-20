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

namespace RB_T120_c67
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

theorem pt0 : ((437930619/625000000) ≤ Real.cos (1627/2048) ∧ Real.cos (1627/2048) ≤ (1401377981/2000000000)) ∧ ((7134668447/10000000000) ≤ Real.sin (1627/2048) ∧ Real.sin (1627/2048) ≤ (222958389/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((24520389/80000000) ≤ Real.cos (2579/2048) ∧ Real.cos (2579/2048) ≤ (1532524313/5000000000)) ∧ ((380747637/400000000) ≤ Real.sin (2579/2048) ∧ Real.sin (2579/2048) ≤ (4759345463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-45174693/2500000000) ≤ Real.cos (1627/1024) ∧ Real.cos (1627/1024) ≤ (-180698771/10000000000)) ∧ ((312448977/312500000) ≤ Real.sin (1627/1024) ∧ Real.sin (1627/1024) ≤ (1999673453/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2321812277/5000000000) ≤ Real.cos (2103/1024) ∧ Real.cos (2103/1024) ≤ (-4643624553/10000000000)) ∧ ((4428226253/5000000000) ≤ Real.sin (2103/1024) ∧ Real.sin (2103/1024) ≤ (8856452507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1224944253/2000000000) ≤ Real.cos (4567/2048) ∧ Real.cos (4567/2048) ≤ (-382795079/625000000)) ∧ ((988115231/1250000000) ≤ Real.sin (4567/2048) ∧ Real.sin (4567/2048) ≤ (7904921849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3630058593/5000000000) ≤ Real.cos (4881/2048) ∧ Real.cos (4881/2048) ≤ (-1452023437/2000000000)) ∧ ((3438411641/5000000000) ≤ Real.sin (4881/2048) ∧ Real.sin (4881/2048) ≤ (6876823283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1014780659/1250000000) ≤ Real.cos (5157/2048) ∧ Real.cos (5157/2048) ≤ (-8118245271/10000000000)) ∧ ((5839014789/10000000000) ≤ Real.sin (5157/2048) ∧ Real.sin (5157/2048) ≤ (583901479/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4382068827/5000000000) ≤ Real.cos (5405/2048) ∧ Real.cos (5405/2048) ≤ (-8764137653/10000000000)) ∧ ((4815588353/10000000000) ≤ Real.sin (5405/2048) ∧ Real.sin (5405/2048) ≤ (2407794177/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4617775923/5000000000) ≤ Real.cos (1407/512) ∧ Real.cos (1407/512) ≤ (-1847110369/2000000000)) ∧ ((383465541/1000000000) ≤ Real.sin (1407/512) ∧ Real.sin (1407/512) ≤ (3834655411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9572521827/10000000000) ≤ Real.cos (5833/2048) ∧ Real.cos (5833/2048) ≤ (-4786260913/5000000000)) ∧ ((2892546607/10000000000) ≤ Real.sin (5833/2048) ∧ Real.sin (5833/2048) ≤ (180784163/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9796392763/10000000000) ≤ Real.cos (1505/512) ∧ Real.cos (1505/512) ≤ (-4898196381/5000000000)) ∧ ((2007657549/10000000000) ≤ Real.sin (1505/512) ∧ Real.sin (1505/512) ≤ (40153151/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-993142441/1000000000) ≤ Real.cos (3097/1024) ∧ Real.cos (3097/1024) ≤ (-9931424409/10000000000)) ∧ ((1169106153/10000000000) ≤ Real.sin (3097/1024) ∧ Real.sin (3097/1024) ≤ (584553077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1249093947/1250000000) ≤ Real.cos (1589/512) ∧ Real.cos (1589/512) ≤ (-399710063/400000000)) ∧ ((380678281/10000000000) ≤ Real.sin (1589/512) ∧ Real.sin (1589/512) ≤ (190339141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9993469591/10000000000) ≤ Real.cos (1627/512) ∧ Real.cos (1627/512) ≤ (-999346959/1000000000)) ∧ ((-180669269/5000000000) ≤ Real.sin (1627/512) ∧ Real.sin (1627/512) ≤ (-361338537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9944423873/10000000000) ≤ Real.cos (3325/1024) ∧ Real.cos (3325/1024) ≤ (-155381623/156250000)) ∧ ((-1052821851/10000000000) ≤ Real.sin (3325/1024) ∧ Real.sin (3325/1024) ≤ (-21056437/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9854308543/10000000000) ≤ Real.cos (53/16) ∧ Real.cos (53/16) ≤ (-4927154271/5000000000)) ∧ ((-850382731/5000000000) ≤ Real.sin (53/16) ∧ Real.sin (53/16) ≤ (-1700765461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1945993533/2000000000) ≤ Real.cos (6911/2048) ∧ Real.cos (6911/2048) ≤ (-608122979/625000000)) ∧ ((-2308187439/10000000000) ≤ Real.sin (6911/2048) ∧ Real.sin (6911/2048) ≤ (-1154093719/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4788348697/5000000000) ≤ Real.cos (879/256) ∧ Real.cos (879/256) ≤ (-9576697393/10000000000)) ∧ ((-2878691897/10000000000) ≤ Real.sin (879/256) ∧ Real.sin (879/256) ≤ (-359836487/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-2350426909/2500000000) ≤ Real.cos (3573/1024) ∧ Real.cos (3573/1024) ≤ (-1880341527/2000000000)) ∧ ((-212939743/625000000) ≤ Real.sin (3573/1024) ∧ Real.sin (3573/1024) ≤ (-3407035887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((6982462949/10000000000) ≤ Real.cos (817/1024) ∧ Real.cos (817/1024) ≤ (139649259/200000000)) ∧ ((894822007/1250000000) ≤ Real.sin (817/1024) ∧ Real.sin (817/1024) ≤ (7158576057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((188658393/625000000) ≤ Real.cos (2589/2048) ∧ Real.cos (2589/2048) ≤ (3018534289/10000000000)) ∧ ((9533543451/10000000000) ≤ Real.sin (2589/2048) ∧ Real.sin (2589/2048) ≤ (2383385863/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-30520113/1250000000) ≤ Real.cos (3267/2048) ∧ Real.cos (3267/2048) ≤ (-244160903/10000000000)) ∧ ((2499254707/2500000000) ≤ Real.sin (3267/2048) ∧ Real.sin (3267/2048) ≤ (9997018829/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-2775610311/10000000000) ≤ Real.cos (3793/2048) ∧ Real.cos (3793/2048) ≤ (-277561031/1000000000)) ∧ ((4803540033/5000000000) ≤ Real.sin (3793/2048) ∧ Real.sin (3793/2048) ≤ (9607080067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-3098896659/5000000000) ≤ Real.cos (2293/1024) ∧ Real.cos (2293/1024) ≤ (-6197793317/10000000000)) ∧ ((980970167/1250000000) ≤ Real.sin (2293/1024) ∧ Real.sin (2293/1024) ≤ (7847761337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-7326926409/10000000000) ≤ Real.cos (4901/2048) ∧ Real.cos (4901/2048) ≤ (-915865801/1250000000)) ∧ ((6805596917/10000000000) ≤ Real.sin (4901/2048) ∧ Real.sin (4901/2048) ≤ (3402798459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-163553803/200000000) ≤ Real.cos (2589/1024) ∧ Real.cos (2589/1024) ≤ (-8177690149/10000000000)) ∧ ((143886639/250000000) ≤ Real.sin (2589/1024) ∧ Real.sin (2589/1024) ≤ (5755465561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-176307219/200000000) ≤ Real.cos (5427/2048) ∧ Real.cos (5427/2048) ≤ (-8815360949/10000000000)) ∧ ((472116631/1000000000) ≤ Real.sin (5427/2048) ∧ Real.sin (5427/2048) ≤ (4721166311/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-1855606703/2000000000) ≤ Real.cos (5651/2048) ∧ Real.cos (5651/2048) ≤ (-4639016757/5000000000)) ∧ ((932674049/2500000000) ≤ Real.sin (5651/2048) ∧ Real.sin (5651/2048) ≤ (3730696197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-1920880429/2000000000) ≤ Real.cos (183/64) ∧ Real.cos (183/64) ≤ (-300137567/312500000)) ∧ ((2784862553/10000000000) ≤ Real.sin (183/64) ∧ Real.sin (183/64) ≤ (1392431277/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-4910084907/5000000000) ≤ Real.cos (6045/2048) ∧ Real.cos (6045/2048) ≤ (-9820169813/10000000000)) ∧ ((943963033/5000000000) ≤ Real.sin (6045/2048) ∧ Real.sin (6045/2048) ≤ (1887926067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-9945465861/10000000000) ≤ Real.cos (1555/512) ∧ Real.cos (1555/512) ≤ (-497273293/500000000)) ∧ ((130366599/1250000000) ≤ Real.sin (1555/512) ∧ Real.sin (1555/512) ≤ (1042932793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-1249597377/1250000000) ≤ Real.cos (3191/1024) ∧ Real.cos (3191/1024) ≤ (-1999355803/2000000000)) ∧ ((63447477/2500000000) ≤ Real.sin (3191/1024) ∧ Real.sin (3191/1024) ≤ (253789909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-9988077091/10000000000) ≤ Real.cos (3267/1024) ∧ Real.cos (3267/1024) ≤ (-998807709/1000000000)) ∧ ((-488176231/10000000000) ≤ Real.sin (3267/1024) ∧ Real.sin (3267/1024) ≤ (-48817623/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-4964840053/5000000000) ≤ Real.cos (6677/2048) ∧ Real.cos (6677/2048) ≤ (-1985936021/2000000000)) ∧ ((-236765961/2000000000) ≤ Real.sin (6677/2048) ∧ Real.sin (6677/2048) ≤ (-295957451/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-2457533911/2500000000) ≤ Real.cos (1703/512) ∧ Real.cos (1703/512) ≤ (-9830135643/10000000000)) ∧ ((-458832297/2500000000) ≤ Real.sin (1703/512) ∧ Real.sin (1703/512) ≤ (-1835329187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-303046939/312500000) ≤ Real.cos (6939/2048) ∧ Real.cos (6939/2048) ≤ (-9697502047/10000000000)) ∧ ((-2440994477/10000000000) ≤ Real.sin (6939/2048) ∧ Real.sin (6939/2048) ≤ (-610248619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-9536446479/10000000000) ≤ Real.cos (1765/512) ∧ Real.cos (1765/512) ≤ (-4768223239/5000000000)) ∧ ((-3009350189/10000000000) ≤ Real.sin (1765/512) ∧ Real.sin (1765/512) ≤ (-752337547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-1870504507/2000000000) ≤ Real.cos (7175/2048) ∧ Real.cos (7175/2048) ≤ (-4676261267/5000000000)) ∧ ((-1769909761/5000000000) ≤ Real.sin (7175/2048) ∧ Real.sin (7175/2048) ≤ (-3539819521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-9148999773/10000000000) ≤ Real.cos (7285/2048) ∧ Real.cos (7285/2048) ≤ (-2287249943/2500000000)) ∧ ((-201840303/500000000) ≤ Real.sin (7285/2048) ∧ Real.sin (7285/2048) ≤ (-4036806059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (135/256) 135 256 (2085865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 134 256 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (135/256) 135 256 (2011339/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 134 256 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 136 256 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((13:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4337995/16777216) :=
  rpow_hi 13 (by norm_num) (135/256) 135 256 (4337995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 136 256 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((14:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4171735/16777216) :=
  rpow_hi 14 (by norm_num) (135/256) 135 256 (4171735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (135/256) 135 256 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 134 256 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨21, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4879790389/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (61368363/125000000) := imul_nn (4879790389/10000000000) (61368363/125000000) hp2 hc2 (by norm_num)
  have hi2 : (496907517/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2499350823/5000000000) := imul_nn (496907517/1000000000) (2499350823/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14879790389/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (186368363/125000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (496907517/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2499350823/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1717295329/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (438572709/2500000000) := imul_nn (1717295329/10000000000) (438572709/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5374186419/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5406854577/10000000000) := imul_nn (5374186419/10000000000) (5406854577/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8298542859/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4165939969/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10343261589/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10405556223/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-2613079/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-71912659/10000000000) := imul_px (-2613079/250000000) (-71912659/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4865323817/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2446177059/5000000000) := imul_nn (4865323817/10000000000) (2446177059/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8246281279/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16591847217/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7604292703/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15297910341/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-598127393/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1155937891/10000000000) := imul_px (-598127393/5000000000) (-1155937891/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4167517339/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2101556781/5000000000) := imul_nn (4167517339/10000000000) (2101556781/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3824076943/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7717954663/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3875220549/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19501023903/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-464709549/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1815222671/10000000000) := imul_px (-464709549/2500000000) (-1815222671/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (348322471/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3523899643/10000000000) := imul_nn (348322471/1000000000) (3523899643/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1679683697/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2724137331/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4571865491/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11512461773/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2259444621/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2214833011/10000000000) := imul_px (-2259444621/10000000000) (-2214833011/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (573135809/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (727257521/2500000000) := imul_nn (573135809/2000000000) (727257521/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2235604991/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2851463411/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (51450013/20000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2593395363/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2496407509/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2453113719/10000000000) := imul_px (-2496407509/10000000000) (-2453113719/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (290293907/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (591468231/2500000000) := imul_nn (290293907/1250000000) (591468231/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (4340808723/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (358109597/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7011839439/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14149913277/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1312370059/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2582471041/10000000000) := imul_px (-1312370059/5000000000) (-2582471041/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1850788389/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (236816783/1250000000) := imul_nn (1850788389/10000000000) (236816783/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (378554833/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1592567221/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5979629229/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15097180409/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-33521519/125000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2641420613/10000000000) := imul_px (-33521519/125000000) (-2641420613/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (360262367/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (741962477/5000000000) := imul_nn (360262367/2500000000) (741962477/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (105473619/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3728848271/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31339195613/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7919571443/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-268866833/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2650784997/10000000000) := imul_px (-268866833/1000000000) (-2650784997/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (543947713/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1129196757/10000000000) := imul_nn (543947713/5000000000) (1129196757/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (343243739/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (539031637/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32427091039/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32807482529/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-266296049/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-328448561/1250000000) := imul_px (-266296049/1000000000) (-328448561/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (97444003/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (409621857/5000000000) := imul_nn (97444003/1250000000) (409621857/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-494118253/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-774762607/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33206643063/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33626726243/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-261362713/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-516183569/2000000000) := imul_px (-261362713/1000000000) (-516183569/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (513502269/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (551215089/10000000000) := imul_nn (513502269/10000000000) (551215089/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2295050071/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4130443059/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8430036333/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8544485333/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3164639/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3178017/1048576) := imul_nn (3164639/1048576) (3178017/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3097/1024) (6689/1048576) (by norm_num) hx14
  have hc14 : (-621180143/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9923764459/10000000000) := cos_encl2 _ (3097/1024) (isub (-621180143/625000000) (-9923764459/10000000000) (imul_py (-993142441/1000000000) (-9931222337/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-3728939/5000000000) (3728939/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (552864271/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232459977/10000000000) := sin_encl2 _ (3097/1024) (iadd (552864271/5000000000) (1232459977/10000000000) (imul_nn (233816473/2000000000) (584553077/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63353823/10000000000) (63353823/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2548975031/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2518992467/10000000000) := imul_px (-2548975031/10000000000) (-2518992467/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (8770997/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (316082797/10000000000) := imul_nn (8770997/312500000) (316082797/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7139075173/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3324717763/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8500204309/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34494024129/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (811861/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (815275/262144) := imul_nn (811861/262144) (815275/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1589/512) (1707/262144) (by norm_num) hx15
  have hc15 : (-1999046087/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9990060859/10000000000) := cos_encl2 _ (1589/512) (isub (-1999046087/2000000000) (-9990060859/10000000000) (imul_py (-1249093947/1250000000) (-4996269859/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2478859/10000000000) (2478859/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (315600527/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (89149593/2000000000) := sin_encl2 _ (1589/512) (iadd (315600527/10000000000) (89149593/2000000000) (imul_nn (38067021/1000000000) (190339141/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-65069683/10000000000) (65069683/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1236918417/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-76454269/312500000) := imul_px (-1236918417/5000000000) (-76454269/312500000) hp15 hc15 (by norm_num)
  have hi15 : (77289643/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (110323393/10000000000) := imul_nn (77289643/10000000000) (110323393/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9612912007/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4547986067/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34078106879/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17302173761/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1662595/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1669501/524288) := imul_nn (1662595/524288) (1669501/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1627/512) (3453/524288) (by norm_num) hx16
  have hc16 : (-4997924697/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4995436523/5000000000) := cos_encl2 _ (1627/512) (isub (-4997924697/5000000000) (-4995436523/5000000000) (imul_py (-9993469591/10000000000) (-9993252849/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-2379803/10000000000) (2379803/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-427156277/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-295512961/10000000000) := sin_encl2 _ (1627/512) (iadd (-427156277/10000000000) (-295512961/10000000000) (imul_py (-180669269/5000000000) (-3613307/100000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65817739/10000000000) (65817739/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-239301617/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-59151421/250000000) := imul_px (-239301617/1000000000) (-59151421/250000000) hp16 hc16 (by norm_num)
  have hi16 : (-102261633/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-874799/125000000) := imul_px (-102261633/10000000000) (-874799/125000000) hp16 hs16 (by norm_num)
  have hS16 : (-12005928177/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5731014487/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16987922623/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17267181801/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (212361/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (213239/65536) := imul_nn (212361/65536) (213239/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3325/1024) (439/65536) (by norm_num) hx17
  have hc17 : (-1990295263/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-62107177/62500000) := cos_encl2 _ (3325/1024) (isub (-1990295263/2000000000) (-62107177/62500000) (imul_py (-9944423873/10000000000) (-4972100381/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3526221/5000000000) (3526221/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1119435653/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-986184427/10000000000) := sin_encl2 _ (3325/1024) (iadd (-1119435653/10000000000) (-986184427/10000000000) (imul_py (-1052821851/10000000000) (-1052798229/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33306901/5000000000) (33306901/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2309072233/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2280367599/10000000000) := imul_px (-2309072233/10000000000) (-2280367599/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-259746163/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-226308689/10000000000) := imul_px (-259746163/10000000000) (-226308689/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-1431500041/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13742396573/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33716099083/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (34308054913/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (216635/65536) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (217541/65536) := imul_nn (216635/65536) (217541/65536) hT hL18 (by norm_num)
  have hd18 := dtrig _ (53/16) (453/65536) (by norm_num) hx18
  have hc18 : (-2466516157/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4921158521/5000000000) := cos_encl2 _ (53/16) (isub (-2466516157/2500000000) (-4921158521/5000000000) (imul_py (-9854308543/10000000000) (-9854073127/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2351217/2000000000) (2351217/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-442220181/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-51019049/312500000) := sin_encl2 _ (53/16) (iadd (-442220181/2500000000) (-51019049/312500000) (imul_py (-850382731/5000000000) (-170072483/1000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34057631/5000000000) (34057631/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1111384611/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1096260551/5000000000) := imul_px (-1111384611/5000000000) (-1096260551/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-199259471/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-36368783/1000000000) := imul_px (-199259471/5000000000) (-36368783/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (-516805301/312500000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-637396707/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33317580141/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (33944367083/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3531099/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3545765/1048576) := imul_nn (3531099/1048576) (3545765/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6911/2048) (7333/1048576) (by norm_num) hx19
  have hc19 : (-4873054749/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9713587903/10000000000) := cos_encl2 _ (6911/2048) (isub (-4873054749/5000000000) (-9713587903/10000000000) (imul_py (-1945993533/2000000000) (-1216216217/1250000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-16141833/10000000000) (16141833/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1188115981/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-280010809/1250000000) := sin_encl2 _ (6911/2048) (iadd (-1188115981/5000000000) (-280010809/1250000000) (imul_py (-2308187439/10000000000) (-461626199/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68044523/10000000000) (68044523/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2135375481/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-525977181/2500000000) := imul_px (-2135375481/10000000000) (-525977181/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-65079141/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-24259509/500000000) := imul_px (-65079141/1250000000) (-24259509/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-18673145113/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18038826399/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (32796947013/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (33459176903/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (449101/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (450995/131072) := imul_nn (449101/131072) (450995/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (879/256) (947/131072) (by norm_num) hx20
  have hc20 : (-9597496049/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-477782439/500000000) := cos_encl2 _ (879/256) (isub (-9597496049/10000000000) (-477782439/500000000) (imul_py (-4788348697/5000000000) (-1915289487/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-4159731/2000000000) (4159731/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2947883887/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-280942477/1000000000) := sin_encl2 _ (879/256) (iadd (-2947883887/10000000000) (-280942477/1000000000) (imul_py (-2878691897/10000000000) (-71965419/250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-6919199/1000000000) (6919199/1000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2047927809/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-50381847/250000000) := imul_px (-2047927809/10000000000) (-50381847/250000000) hp20 hc20 (by norm_num)
  have hi20 : (-125804759/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-74063003/1250000000) := imul_px (-125804759/2000000000) (-74063003/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-10360536461/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20054100279/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (16083961609/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (32866672879/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3651217/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3666287/1048576) := imul_nn (3651217/1048576) (3666287/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3573/1024) (7535/1048576) (by norm_num) hx21
  have hc21 : (-4713095189/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9376982151/10000000000) := cos_encl2 _ (3573/1024) (isub (-4713095189/5000000000) (-9376982151/10000000000) (imul_py (-2350426909/2500000000) (-9401464893/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-12241371/5000000000) (12241371/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1737297979/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-3339387851/10000000000) := sin_encl2 _ (3573/1024) (iadd (-1737297979/5000000000) (-3339387851/10000000000) (imul_py (-212939743/625000000) (-3406947921/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6756007/1000000000) (6756007/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-490351111/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-964047771/5000000000) := imul_px (-490351111/2500000000) (-964047771/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-722994941/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-343322549/5000000000) := imul_px (-722994941/10000000000) (-343322549/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-11341238683/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-21982195821/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (31444928277/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (32180027781/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (2640439537/2500000000) (439472999/400000000) hM hS21 (by norm_num)
  have e2 := imul_nn (8991284179/2500000000) (7391350131/2000000000) hT hI21 (by norm_num)
  have e3 := icmul (-10297373331/2500000000) (-20245003191/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (266870077/500000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (232924039/312500000) := iadd (266870077/500000000) (232924039/312500000) (iadd (2907930929/625000000) (4794357563/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-26049407601/10000000000) (-2514213647/1000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-15587200957/10000000000) (-15108305383/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-15182893761/10000000000) (-7209773529/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (86961121/250000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (703494781/1250000000) := isub (86961121/250000000) (703494781/1250000000) (isub (-5470551109/5000000000) (-9554935513/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (266870077/500000000)^2 ≤ PRe 21 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (86961121/250000000)^2 ≤ PIm 21 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 21 σ t (33/64) (133/256) (147/128) (54547/262144) (266870077/500000000) (86961121/250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (973319167/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4896193743/10000000000) := imul_nn (973319167/2000000000) (4896193743/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2477819599/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4985185063/10000000000) := imul_nn (2477819599/5000000000) (4985185063/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2973319167/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14896193743/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2477819599/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4985185063/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (427485393/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (436694601/2500000000) := imul_nn (427485393/2500000000) (436694601/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (267558661/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (168240647/312500000) := imul_nn (267558661/500000000) (168240647/312500000) hp3 hs3 (by norm_num)
  have hS3 : (16576537407/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16642972147/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5153406209/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10368885767/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-103958669/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-7152429/1000000000) := imul_px (-103958669/10000000000) (-7152429/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2419524169/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4865932333/10000000000) := imul_nn (2419524169/5000000000) (4865932333/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8236289369/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16571447857/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3786465189/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (152348181/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-594378813/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-574346749/5000000000) := imul_px (-594378813/5000000000) (-574346749/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4141399041/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4176771839/10000000000) := imul_nn (4141399041/10000000000) (4176771839/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1910477639/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15422754359/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19287259797/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19411589939/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-369174713/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-45064049/250000000) := imul_px (-369174713/2000000000) (-45064049/250000000) hp6 hc6 (by norm_num)
  have hi6 : (864732529/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1749660947/5000000000) := imul_nn (864732529/2500000000) (1749660947/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (13437947547/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13620192399/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22746189913/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22910911833/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2242335221/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-68689411/312500000) := imul_px (-2242335221/10000000000) (-68689411/312500000) hp7 hc7 (by norm_num)
  have hi7 : (710994661/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2887001769/10000000000) := imul_nn (710994661/2500000000) (2887001769/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5597806163/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11422131247/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25590168557/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12898956801/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2476211529/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-608317121/2500000000) := imul_px (-2476211529/10000000000) (-608317121/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (460712773/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (586683243/2500000000) := imul_nn (460712773/2000000000) (586683243/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (8719400797/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8988862763/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13946866211/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14072323287/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-325288561/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-256040079/1000000000) := imul_px (-325288561/1250000000) (-256040079/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (917485613/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1878343141/10000000000) := imul_nn (917485613/5000000000) (1878343141/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6117092309/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6428461973/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (929021989/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6004597943/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-21261671/80000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2617769149/10000000000) := imul_px (-21261671/80000000) (-2617769149/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1428146211/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1470637607/10000000000) := imul_nn (1428146211/10000000000) (1470637607/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1729691717/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (476336603/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31156849859/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15746813661/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2663601509/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-656517901/2500000000) := imul_px (-2663601509/10000000000) (-656517901/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (43110117/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (559334551/5000000000) := imul_nn (43110117/400000000) (559334551/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (31831277/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (59231061/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1007331337/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4076537053/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2637237037/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2602206857/10000000000) := imul_px (-2637237037/10000000000) (-2602206857/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (772021811/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1584629/19531250) := imul_nn (772021811/10000000000) (1584629/19531250) hp12 hs12 (by norm_num)
  have hS12 : (-230181889/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1417585637/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6601324919/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4177953309/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2587571343/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1277593973/5000000000) := imul_px (-2587571343/10000000000) (-1277593973/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (25419151/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (68214989/1250000000) := imul_nn (25419151/500000000) (68214989/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-885805291/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3972773583/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6703001523/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2123084149/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14 : (3164639/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3178017/1048576) := imul_nn (3164639/1048576) (3178017/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3097/1024) (6689/1048576) (by norm_num) hx14
  have hc14 : (-621180143/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9923764459/10000000000) := cos_encl2 _ (3097/1024) (isub (-621180143/625000000) (-9923764459/10000000000) (imul_py (-993142441/1000000000) (-9931222337/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-3728939/5000000000) (3728939/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (552864271/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232459977/10000000000) := sin_encl2 _ (3097/1024) (iadd (552864271/5000000000) (1232459977/10000000000) (imul_nn (233816473/2000000000) (584553077/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63353823/10000000000) (63353823/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-504566571/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1246579003/5000000000) := imul_px (-504566571/2000000000) (-1246579003/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (277793369/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (156420533/5000000000) := imul_nn (277793369/10000000000) (156420533/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-695185931/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6465931589/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4224100123/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (685643749/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15 : (811861/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (815275/262144) := imul_nn (811861/262144) (815275/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1589/512) (1707/262144) (by norm_num) hx15
  have hc15 : (-1999046087/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9990060859/10000000000) := cos_encl2 _ (1589/512) (isub (-1999046087/2000000000) (-9990060859/10000000000) (imul_py (-1249093947/1250000000) (-4996269859/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2478859/10000000000) (2478859/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (315600527/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (89149593/2000000000) := sin_encl2 _ (1589/512) (iadd (315600527/10000000000) (89149593/2000000000) (imul_nn (38067021/1000000000) (190339141/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-65069683/10000000000) (65069683/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1223902801/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2420792749/10000000000) := imul_px (-1223902801/5000000000) (-2420792749/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (76476357/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (109162503/10000000000) := imul_nn (76476357/10000000000) (109162503/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-587479057/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4443362169/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (33869277341/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34391349953/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16 : (1662595/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1669501/524288) := imul_nn (1662595/524288) (1669501/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1627/512) (3453/524288) (by norm_num) hx16
  have hc16 : (-4997924697/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4995436523/5000000000) := cos_encl2 _ (1627/512) (isub (-4997924697/5000000000) (-4995436523/5000000000) (imul_py (-9993469591/10000000000) (-9993252849/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-2379803/10000000000) (2379803/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-427156277/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-295512961/10000000000) := sin_encl2 _ (1627/512) (iadd (-427156277/10000000000) (-295512961/10000000000) (imul_py (-180669269/5000000000) (-3613307/100000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65817739/10000000000) (65817739/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-295904791/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2340569931/10000000000) := imul_px (-295904791/1250000000) (-2340569931/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-101160059/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-69230061/10000000000) := imul_px (-101160059/10000000000) (-69230061/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-294172581/250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11227294269/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16884058641/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8580529973/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp90 rp91 h1 h2
  have hx17 : (212361/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (213239/65536) := imul_nn (212361/65536) (213239/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3325/1024) (439/65536) (by norm_num) hx17
  have hc17 : (-1990295263/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-62107177/62500000) := cos_encl2 _ (3325/1024) (isub (-1990295263/2000000000) (-62107177/62500000) (imul_py (-9944423873/10000000000) (-4972100381/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3526221/5000000000) (3526221/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1119435653/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-986184427/10000000000) := sin_encl2 _ (3325/1024) (iadd (-1119435653/10000000000) (-986184427/10000000000) (imul_py (-1052821851/10000000000) (-1052798229/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33306901/5000000000) (33306901/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2283658541/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1127634439/5000000000) := imul_px (-2283658541/10000000000) (-1127634439/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-8027731/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-223817837/10000000000) := imul_px (-8027731/312500000) (-223817837/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14050561781/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13482563147/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3351122989/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6819660411/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (6425283999/10000000000) (421928491/625000000) hM hS17 (by norm_num)
  have e2 := imul_nn (19164234593/5000000000) (39159768767/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-38822195197/10000000000) (-19169785463/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1482889497/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (7571053697/10000000000) := iadd (1482889497/2500000000) (7571053697/10000000000) (iadd (8950750637/2000000000) (45910624623/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8068096023/5000000000) (-15420681599/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-8191584283/5000000000) (-7985097747/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (-136471427/312500000) (-3804903229/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3638906677/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (5329572631/10000000000) := isub (3638906677/10000000000) (5329572631/10000000000) (isub (-20749569/1250000000) (962486967/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1482889497/2500000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3638906677/10000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (133/256) (67/128) (147/128) (3850025/16777216) (1482889497/2500000000) (3638906677/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨22, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt92.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt92.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt92.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt92.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2430939181/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (978651083/2000000000) := imul_nn (2430939181/5000000000) (978651083/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4984957441/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5016221087/10000000000) := imul_nn (4984957441/10000000000) (5016221087/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7430939181/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2978651083/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4984957441/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5016221087/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt93.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt93.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt93.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt93.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (845660857/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (863790261/5000000000) := imul_nn (845660857/5000000000) (863790261/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2691379059/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (216604209/400000000) := imul_nn (2691379059/5000000000) (216604209/400000000) hp3 hs3 (by norm_num)
  have hS3 : (4138300019/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16620835937/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10367715559/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1303915789/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt94.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt94.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt94.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt94.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-135880009/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-102491843/10000000000) := imul_px (-135880009/10000000000) (-102491843/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (972911483/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4891804119/10000000000) := imul_nn (972911483/2000000000) (4891804119/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16417320067/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8259172047/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7616136487/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15323130431/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt95.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt95.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt95.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt95.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-306630863/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-23738227/200000000) := imul_px (-306630863/2500000000) (-23738227/200000000) hp5 hc5 (by norm_num)
  have hi5 : (831763979/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1048590259/2500000000) := imul_nn (831763979/2000000000) (1048590259/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (3038159323/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1916429093/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19391092869/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19517491467/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt96.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt96.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt96.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt96.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-37750937/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1844548837/10000000000) := imul_px (-37750937/200000000) (-1844548837/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (433495873/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (877105181/2500000000) := imul_nn (433495873/1250000000) (877105181/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2660649953/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13486883907/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22859059853/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23025912191/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt97.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt97.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt97.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt97.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-571422199/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-448393247/2000000000) := imul_px (-571422199/2500000000) (-448393247/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2845106011/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2887847147/10000000000) := imul_nn (2845106011/10000000000) (2887847147/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11017560969/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1405614709/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3213020733/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12956879669/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt98.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt98.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt98.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt98.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2519194797/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2475871311/10000000000) := imul_px (-2519194797/10000000000) (-2475871311/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2298014187/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2341654041/10000000000) := imul_nn (2298014187/10000000000) (2341654041/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2124591543/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8769046361/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28002180051/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28255413379/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt99.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt99.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt99.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt99.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1321914171/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2601510239/10000000000) := imul_px (-1321914171/5000000000) (-2601510239/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (911944071/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (466961657/2500000000) := imul_nn (911944071/5000000000) (466961657/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (585453783/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3083768061/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29826068193/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30123260007/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt100.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt100.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt100.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt100.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-337139059/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2657139781/10000000000) := imul_px (-337139059/1250000000) (-2657139781/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (11035589/78125000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (727534961/5000000000) := imul_nn (11035589/78125000) (727534961/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1578712679/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3510396341/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6247724717/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31578329929/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt101.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt101.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt101.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt101.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-270084163/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-532634029/2000000000) := imul_px (-270084163/1000000000) (-532634029/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (105788897/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (549550813/5000000000) := imul_nn (105788897/1000000000) (549550813/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (28536483/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (211806549/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6459302511/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6535486311/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt102.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-534326683/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-164783331/625000000) := imul_px (-534326683/2000000000) (-164783331/625000000) hp12 hc12 (by norm_num)
  have hi12 : (374942063/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (394698883/5000000000) := imul_nn (374942063/5000000000) (394698883/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2215049687/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-17893071/100000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33046396681/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33466829321/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt103.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt103.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt103.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt103.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1309835623/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2587481471/10000000000) := imul_px (-1309835623/5000000000) (-2587481471/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (96471251/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (518869951/10000000000) := imul_nn (96471251/2000000000) (518869951/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4834720933/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4376788571/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4191094117/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4248212409/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt104.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt104.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt104.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt104.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-159522073/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2522778307/10000000000) := imul_px (-159522073/625000000) (-2522778307/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (248779279/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (283588611/10000000000) := imul_nn (248779279/10000000000) (283588611/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7387074101/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3449783439/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6755506443/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34269287883/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1630379/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1637205/524288) := imul_nn (1630379/524288) (1637205/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3191/1024) (3413/524288) (by norm_num) hx15
  have hc15 : (-9998431133/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-249872877/250000000) := cos_encl2 _ (3191/1024) (isub (-9998431133/10000000000) (-249872877/250000000) (imul_py (-1249597377/1250000000) (-9996567197/10000000000) pt105.1 hd15.1 (by norm_num)) (imul_px (-1652117/10000000000) (1652117/10000000000) pt105.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (188707689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1275467/40000000) := sin_encl2 _ (3191/1024) (iadd (188707689/10000000000) (1275467/40000000) (imul_nn (25378453/1000000000) (253789909/10000000000) pt105.2 hd15.1 (by norm_num)) (imul_nx (-65076841/10000000000) (65076841/10000000000) pt105.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-618657253/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2447725393/10000000000) := imul_px (-618657253/2500000000) (-2447725393/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (46213959/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (78920073/10000000000) := imul_nn (46213959/10000000000) (78920073/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9861703113/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9347292271/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16911873087/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8587051989/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1669185/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1676223/524288) := imul_nn (1669185/524288) (1676223/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3267/1024) (3519/524288) (by norm_num) hx16
  have hc16 : (-9991353711/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4992287743/5000000000) := cos_encl2 _ (3267/1024) (isub (-9991353711/10000000000) (-4992287743/5000000000) (imul_py (-9988077091/10000000000) (-4993926053/5000000000) pt106.1 hd16.1 (by norm_num)) (imul_nx (-163831/500000000) (163831/500000000) pt106.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-138803951/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-21056283/500000000) := sin_encl2 _ (3267/1024) (iadd (-138803951/2500000000) (-21056283/500000000) (imul_py (-488176231/10000000000) (-488165233/10000000000) pt106.2 hd16.1 (by norm_num)) (imul_nx (-67039573/10000000000) (67039573/10000000000) pt106.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2391939899/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2364565441/10000000000) := imul_px (-2391939899/10000000000) (-2364565441/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-13291921/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-99731749/10000000000) := imul_px (-13291921/1000000000) (-99731749/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-3063410753/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-731991107/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8422706741/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (34248476207/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1705749/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1712875/524288) := imul_nn (1705749/524288) (1712875/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6677/2048) (3563/524288) (by norm_num) hx17
  have hc17 : (-2484431319/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4960702819/5000000000) := cos_encl2 _ (6677/2048) (isub (-2484431319/2500000000) (-4960702819/5000000000) (imul_py (-4964840053/5000000000) (-1241181351/1250000000) pt107.1 hd17.1 (by norm_num)) (imul_nx (-804517/1000000000) (804517/1000000000) pt107.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-39103461/312500000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1116321519/10000000000) := sin_encl2 _ (6677/2048) (iadd (-39103461/312500000) (-1116321519/10000000000) (imul_py (-236765961/2000000000) (-591901233/5000000000) pt107.2 hd17.1 (by norm_num)) (imul_nx (-67480947/10000000000) (67480947/10000000000) pt107.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-36029399/156250000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2276754983/10000000000) := imul_px (-36029399/156250000) (-2276754983/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-58069111/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-256172429/10000000000) := imul_px (-58069111/2000000000) (-256172429/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3639881137/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2797722539/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33400481409/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16996151889/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1740313/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1747431/524288) := imul_nn (1740313/524288) (1747431/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1703/512) (3559/524288) (by norm_num) hx18
  have hc18 : (-393703773/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9817450473/10000000000) := cos_encl2 _ (1703/512) (isub (-393703773/400000000) (-9817450473/10000000000) (imul_py (-2457533911/2500000000) (-4914954577/5000000000) pt108.1 hd18.1 (by norm_num)) (imul_nx (-12458681/10000000000) (12458681/10000000000) pt108.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-475514661/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-442139361/2500000000) := sin_encl2 _ (1703/512) (iadd (-475514661/2500000000) (-442139361/2500000000) (imul_py (-458832297/2500000000) (-18352869/100000000) pt108.2 hd18.1 (by norm_num)) (imul_nx (-4170591/625000000) (4170591/625000000) pt108.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2217481493/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-546745427/2500000000) := imul_px (-2217481493/10000000000) (-546745427/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-428523183/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-196986111/5000000000) := imul_px (-428523183/10000000000) (-196986111/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-16777006041/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16175594403/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (16485979113/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (8399582889/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3545299/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3560237/1048576) := imul_nn (3545299/1048576) (3560237/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6939/2048) (7469/1048576) (by norm_num) hx19
  have hc19 : (-2428722309/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9679868847/10000000000) := cos_encl2 _ (6939/2048) (isub (-2428722309/2500000000) (-9679868847/10000000000) (imul_py (-303046939/312500000) (-1939451207/2000000000) pt109.1 hd19.1 (by norm_num)) (imul_nx (-4346797/2500000000) (4346797/2500000000) pt109.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2510069721/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2371857307/10000000000) := sin_encl2 _ (6939/2048) (iadd (-2510069721/10000000000) (-2371857307/10000000000) (imul_py (-2440994477/10000000000) (-2440932551/10000000000) pt109.2 hd19.1 (by norm_num)) (imul_nx (-17268811/2500000000) (17268811/2500000000) pt109.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2128535113/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-419321073/2000000000) := imul_px (-2128535113/10000000000) (-419321073/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-549957021/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-102746201/2000000000) := imul_px (-549957021/10000000000) (-102746201/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9452770577/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2284024971/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (6484400241/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (33084600551/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1803591/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1811129/524288) := imul_nn (1803591/524288) (1811129/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1765/512) (3769/524288) (by norm_num) hx20
  have hc20 : (-9558080087/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9514566453/10000000000) := cos_encl2 _ (1765/512) (isub (-9558080087/10000000000) (-9514566453/10000000000) (imul_py (-9536446479/10000000000) (-9536200061/10000000000) pt110.1 hd20.1 (by norm_num)) (imul_nx (-2704201/1250000000) (2704201/1250000000) pt110.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3077905767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-58814337/200000000) := sin_encl2 _ (1765/512) (iadd (-3077905767/10000000000) (-58814337/200000000) (imul_py (-3009350189/10000000000) (-752318107/2500000000) pt110.2 hd20.1 (by norm_num)) (imul_nx (-34277789/5000000000) (34277789/5000000000) pt110.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2039517173/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2006609671/10000000000) := imul_px (-2039517173/10000000000) (-2006609671/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-131353611/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-620193353/10000000000) := imul_px (-131353611/2000000000) (-620193353/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20945058327/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20278809439/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (635304663/200000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (16232203599/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (916487/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (920313/262144) := imul_nn (916487/262144) (920313/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7175/2048) (1913/262144) (by norm_num) hx21
  have hc21 : (-375134177/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1865288323/2000000000) := cos_encl2 _ (7175/2048) (isub (-375134177/400000000) (-1865288323/2000000000) (imul_py (-1870504507/2000000000) (-1870454701/2000000000) pt111.1 hd21.1 (by norm_num)) (imul_nx (-2583189/1000000000) (2583189/1000000000) pt111.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-451008713/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-867868771/2500000000) := sin_encl2 _ (7175/2048) (iadd (-451008713/1250000000) (-867868771/2500000000) (imul_py (-1769909761/5000000000) (-1769862633/5000000000) pt111.2 hd21.1 (by norm_num)) (imul_nx (-34125091/5000000000) (34125091/5000000000) pt111.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-78058029/400000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-383540679/2000000000) := imul_px (-78058029/400000000) (-383540679/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-750768197/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-713804881/10000000000) := imul_px (-750768197/10000000000) (-713804881/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-5724127263/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-11098256417/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (31014464953/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (31750602317/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp113 rp114 h1 h2
  have hx22 : (3722307/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3737533/1048576) := imul_nn (3722307/1048576) (3737533/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7285/2048) (7613/1048576) (by norm_num) hx22
  have hc22 : (-143411067/156250000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2279862531/2500000000) := cos_encl2 _ (7285/2048) (isub (-143411067/156250000) (-2279862531/2500000000) (imul_py (-9148999773/10000000000) (-9148758639/10000000000) pt112.1 hd22.1 (by norm_num)) (imul_nx (-5861703/2000000000) (5861703/2000000000) pt112.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-16412923/40000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1985137487/5000000000) := sin_encl2 _ (7285/2048) (iadd (-16412923/40000000) (-1985137487/5000000000) (imul_py (-201840303/500000000) (-252293729/625000000) pt112.2 hd22.1 (by norm_num)) (imul_nx (-6642469/1000000000) (6642469/1000000000) pt112.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1864559417/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-366073073/2000000000) := imul_px (-1864559417/10000000000) (-366073073/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-208391277/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-796874121/10000000000) := imul_px (-208391277/2500000000) (-796874121/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-24761068469/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24026878199/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6036179969/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (7738432049/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (5772082067/5000000000) (599682127/500000000) hM hS22 (by norm_num)
  have e2 := imul_nn (6932175433/2000000000) (35693517827/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (-20510153587/5000000000) (-4026803803/1000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (41477873/80000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (7419122337/10000000000) := iadd (41477873/80000000) (7419122337/10000000000) (iadd (46205041299/10000000000) (47687160367/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-28552607079/10000000000) (-27593367931/10000000000) hT hS22 (by norm_num)
  have f2 := imul_py (-2998642419/2000000000) (-7250489611/5000000000) hM hI22 (by norm_num)
  have f3 := icmul (-2292304047/1250000000) (-8765615331/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (695920561/2000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (286913827/500000000) := isub (695920561/2000000000) (286913827/500000000) (isub (-14051627857/10000000000) (-3150038959/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (41477873/80000000)^2 ≤ PRe 22 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (695920561/2000000000)^2 ≤ PIm 22 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 22 σ t (33/64) (133/256) (369/320) (1704133/8388608) (41477873/80000000) (695920561/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt92.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt92.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt92.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt92.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4848732241/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (122000599/250000000) := imul_nn (4848732241/10000000000) (122000599/250000000) hp2 hc2 (by norm_num)
  have hi2 : (1242869631/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5002657131/10000000000) := imul_nn (1242869631/2500000000) (5002657131/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14848732241/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (372000599/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1242869631/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5002657131/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt93.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt93.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt93.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt93.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1684079181/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (215022809/1250000000) := imul_nn (1684079181/10000000000) (215022809/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1339927053/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5391916021/10000000000) := imul_nn (1339927053/2500000000) (5391916021/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8266405711/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (518756451/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (645699171/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (324830411/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt94.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt94.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt94.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt94.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-135146171/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-10193833/1000000000) := imul_px (-135146171/10000000000) (-10193833/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (1209571519/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (608173163/1250000000) := imul_nn (1209571519/2500000000) (608173163/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (16397665251/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8249134051/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3792368203/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1907494807/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt95.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt95.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt95.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt95.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1218836593/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1179472843/10000000000) := imul_px (-1218836593/10000000000) (-1179472843/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (516594513/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4168074167/10000000000) := imul_nn (516594513/1250000000) (4168074167/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7589414329/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15318795259/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4825557229/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19428032623/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt96.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt96.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt96.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt96.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1874381987/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-3577507/19531250) := imul_px (-1874381987/10000000000) (-3577507/19531250) hp6 hc6 (by norm_num)
  have hi6 : (430472351/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1741975467/5000000000) := imul_nn (430472351/1250000000) (1741975467/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (13304446671/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (539484467/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5686501931/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22911983557/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt97.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt97.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt97.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt97.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-453676133/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-222498891/1000000000) := imul_px (-453676133/2000000000) (-222498891/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2823561399/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2865979237/10000000000) := imul_nn (2823561399/10000000000) (2865979237/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5518033003/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2252424553/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25569569123/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12888981397/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt98.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt98.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt98.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt98.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-624703617/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-613960493/2500000000) := imul_px (-624703617/2500000000) (-613960493/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2279423679/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2322710019/10000000000) := imul_nn (2279423679/10000000000) (2322710019/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4268625769/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8806280793/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13924496401/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28100672813/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt99.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt99.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt99.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt99.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-131061679/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-103171091/400000000) := imul_px (-131061679/500000000) (-103171091/400000000) hp9 hc9 (by norm_num)
  have hi9 : (904150437/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1851883583/10000000000) := imul_nn (904150437/5000000000) (1851883583/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2958008979/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3113501759/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7414323419/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7488139099/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt100.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt100.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt100.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt100.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1336481007/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1316673783/5000000000) := imul_px (-1336481007/5000000000) (-1316673783/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1399907273/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1442040949/10000000000) := imul_nn (1399907273/10000000000) (1442040949/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (405381993/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (224603497/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31057200949/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6278919469/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt101.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt101.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt101.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt101.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-535132263/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-527668257/2000000000) := imul_px (-535132263/2000000000) (-527668257/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (524013111/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (136106819/1250000000) := imul_nn (524013111/5000000000) (136106819/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (567394629/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (955314667/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32105227171/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32483451897/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt102.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2645826183/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1305532631/5000000000) := imul_px (-2645826183/10000000000) (-1305532631/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (148528099/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (195443101/2500000000) := imul_nn (148528099/2000000000) (195443101/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1039215777/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-331150119/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16423933833/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33265224301/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt103.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt103.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt103.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt103.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-648388801/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2561686137/10000000000) := imul_px (-648388801/2500000000) (-2561686137/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (477547509/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (513697229/10000000000) := imul_nn (477547509/10000000000) (513697229/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2335993379/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1054359183/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1333016607/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3377892153/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt104.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt104.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt104.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt104.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1263088173/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1248452509/5000000000) := imul_px (-1263088173/5000000000) (-1248452509/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (246227831/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (140340069/5000000000) := imul_nn (246227831/10000000000) (140340069/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-224942597/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-26857367/40000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16785821503/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8514900417/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15 : (1630379/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1637205/524288) := imul_nn (1630379/524288) (1637205/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3191/1024) (3413/524288) (by norm_num) hx15
  have hc15 : (-9998431133/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-249872877/250000000) := cos_encl2 _ (3191/1024) (isub (-9998431133/10000000000) (-249872877/250000000) (imul_py (-1249597377/1250000000) (-9996567197/10000000000) pt105.1 hd15.1 (by norm_num)) (imul_px (-1652117/10000000000) (1652117/10000000000) pt105.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (188707689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1275467/40000000) := sin_encl2 _ (3191/1024) (iadd (188707689/10000000000) (1275467/40000000) (imul_nn (25378453/1000000000) (253789909/10000000000) pt105.2 hd15.1 (by norm_num)) (imul_nx (-65076841/10000000000) (65076841/10000000000) pt105.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-489717889/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-18921633/78125000) := imul_px (-489717889/2000000000) (-18921633/78125000) hp15 hc15 (by norm_num)
  have hi15 : (45727669/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (19522407/2500000000) := imul_nn (45727669/10000000000) (19522407/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-9646752549/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4568155387/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1344694827/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1066802853/312500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16 : (1669185/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1676223/524288) := imul_nn (1669185/524288) (1676223/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3267/1024) (3519/524288) (by norm_num) hx16
  have hc16 : (-9991353711/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4992287743/5000000000) := cos_encl2 _ (3267/1024) (isub (-9991353711/10000000000) (-4992287743/5000000000) (imul_py (-9988077091/10000000000) (-4993926053/5000000000) pt106.1 hd16.1 (by norm_num)) (imul_nx (-163831/500000000) (163831/500000000) pt106.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-138803951/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-21056283/500000000) := sin_encl2 _ (3267/1024) (iadd (-138803951/2500000000) (-21056283/500000000) (imul_py (-488176231/10000000000) (-488165233/10000000000) pt106.2 hd16.1 (by norm_num)) (imul_nx (-67039573/10000000000) (67039573/10000000000) pt106.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2366173651/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2339094597/10000000000) := imul_px (-2366173651/10000000000) (-2339094597/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-131487389/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-98657449/10000000000) := imul_px (-131487389/10000000000) (-98657449/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-60064631/50000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11475405371/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16742941643/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (34039033847/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp90 rp91 h1 h2
  have hx17 : (1705749/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1712875/524288) := imul_nn (1705749/524288) (1712875/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6677/2048) (3563/524288) (by norm_num) hx17
  have hc17 : (-2484431319/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4960702819/5000000000) := cos_encl2 _ (6677/2048) (isub (-2484431319/2500000000) (-4960702819/5000000000) (imul_py (-4964840053/5000000000) (-1241181351/1250000000) pt107.1 hd17.1 (by norm_num)) (imul_nx (-804517/1000000000) (804517/1000000000) pt107.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-39103461/312500000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1116321519/10000000000) := sin_encl2 _ (6677/2048) (iadd (-39103461/312500000) (-1116321519/10000000000) (imul_py (-236765961/2000000000) (-591901233/5000000000) pt107.2 hd17.1 (by norm_num)) (imul_nx (-67480947/10000000000) (67480947/10000000000) pt107.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2280502961/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-281462003/1250000000) := imul_px (-2280502961/10000000000) (-281462003/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (-287150007/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-253352883/10000000000) := imul_px (-287150007/10000000000) (-253352883/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14293429161/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2745420279/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33198733279/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8446420241/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp115 rp116 h1 h2
  have hx18 : (1740313/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1747431/524288) := imul_nn (1740313/524288) (1747431/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1703/512) (3559/524288) (by norm_num) hx18
  have hc18 : (-393703773/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9817450473/10000000000) := cos_encl2 _ (1703/512) (isub (-393703773/400000000) (-9817450473/10000000000) (imul_py (-2457533911/2500000000) (-4914954577/5000000000) pt108.1 hd18.1 (by norm_num)) (imul_nx (-12458681/10000000000) (12458681/10000000000) pt108.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-475514661/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-442139361/2500000000) := sin_encl2 _ (1703/512) (iadd (-475514661/2500000000) (-442139361/2500000000) (imul_py (-458832297/2500000000) (-18352869/100000000) pt108.2 hd18.1 (by norm_num)) (imul_nx (-4170591/625000000) (4170591/625000000) pt108.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1096292903/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2162428157/10000000000) := imul_px (-1096292903/5000000000) (-2162428157/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-105928037/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-4869363/125000000) := imul_px (-105928037/2500000000) (-4869363/125000000) hp18 hs18 (by norm_num)
  have hS18 : (-16486014967/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-993095597/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (32775021131/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (8349032981/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (7572353927/10000000000) (1980253751/2500000000) hM hS18 (by norm_num)
  have e2 := imul_nn (3764006333/1000000000) (308079317/80000000) hT hI18 (by norm_num)
  have e3 := icmul (-9866636127/2500000000) (-19461853413/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (5745872749/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (7507222803/10000000000) := iadd (5745872749/10000000000) (7507222803/10000000000) (iadd (45212417257/10000000000) (46430929629/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19010436009/10000000000) (-9124065797/5000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-16045797761/10000000000) (-15619346007/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (-953352333/1250000000) (-43824267/62500000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (1810396359/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (5424484831/10000000000) := isub (1810396359/5000000000) (5424484831/10000000000) (isub (-1695545001/5000000000) (-2202333833/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5745872749/10000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1810396359/5000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (133/256) (67/128) (369/320) (3737377/16777216) (5745872749/10000000000) (1810396359/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp117 rp118 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2426718361/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2441477421/5000000000) := imul_nn (2426718361/5000000000) (2441477421/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2471119657/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (77682899/156250000) := imul_nn (2471119657/5000000000) (77682899/156250000) hp2 hs2 (by norm_num)
  have hS2 : (7426718361/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7441477421/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2471119657/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (77682899/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp119 rp120 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (106413697/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2174123/12500000) := imul_nn (106413697/625000000) (2174123/12500000) hp3 hc3 (by norm_num)
  have hi3 : (2664129043/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (214425871/400000000) := imul_nn (2664129043/5000000000) (214425871/400000000) hp3 hs3 (by norm_num)
  have hS3 : (8278027937/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8311126621/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (51352487/50000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10332352311/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp121 rp122 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-51698617/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-35569009/5000000000) := imul_px (-51698617/5000000000) (-35569009/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2406457343/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (302478349/625000000) := imul_nn (2406457343/5000000000) (302478349/625000000) hp4 hs4 (by norm_num)
  have hS4 : (205658233/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2068889403/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7541706043/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3034401179/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp123 rp124 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-590653777/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-71343401/625000000) := imul_px (-590653777/5000000000) (-71343401/625000000) hp5 hc5 (by norm_num)
  have hi5 : (41154441/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (103764889/250000000) := imul_nn (41154441/100000000) (103764889/250000000) hp5 hs5 (by norm_num)
  have hS5 : (7635675543/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1926202601/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9599428093/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3864520291/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp125 rp126 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-916499541/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1789989901/10000000000) := imul_px (-916499541/5000000000) (-1789989901/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1717402817/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (868728761/2500000000) := imul_nn (1717402817/5000000000) (868728761/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3359588001/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13619630907/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1131683091/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22797516499/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp127 rp128 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-445071023/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2181416639/10000000000) := imul_px (-445071023/2000000000) (-2181416639/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (282244301/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2865139919/10000000000) := imul_nn (282244301/1000000000) (2865139919/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11212996889/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2859553567/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2545610483/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12831328209/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp129 rp130 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-491235891/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-150848967/625000000) := imul_px (-491235891/2000000000) (-150848967/625000000) hp8 hc8 (by norm_num)
  have hi8 : (571232039/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1163874177/5000000000) := imul_nn (571232039/2500000000) (1163874177/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (4378408717/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2256157699/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13870516493/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6997601193/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp131 rp132 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2580068723/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-634629753/2500000000) := imul_px (-2580068723/10000000000) (-634629753/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1819289137/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (372458101/2000000000) := imul_nn (1819289137/10000000000) (372458101/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (6176748711/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (810763973/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29560322123/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29852695277/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp133 rp134 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-658477897/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2594329119/10000000000) := imul_px (-658477897/2500000000) (-2594329119/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1415358303/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1457469429/10000000000) := imul_nn (1415358303/10000000000) (1457469429/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3542837123/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (778356533/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15487840213/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15655082353/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp135 rp136 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2638768653/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1300794427/5000000000) := imul_px (-2638768653/10000000000) (-1300794427/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (533852541/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (277059927/2500000000) := imul_nn (533852541/5000000000) (277059927/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (90406847/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1290193811/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8010846377/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16209202207/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp137 rp138 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-326470279/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-80533459/312500000) := imul_px (-326470279/1250000000) (-80533459/312500000) hp12 hc12 (by norm_num)
  have hi12 : (764564421/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (803492879/10000000000) := imul_nn (764564421/10000000000) (803492879/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-853846881/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1286876877/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32807949929/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33221897293/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp139 rp140 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1280887571/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-632428513/2500000000) := imul_px (-1280887571/5000000000) (-632428513/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (251657353/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (270139741/5000000000) := imul_nn (251657353/5000000000) (270139741/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-533683613/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3816590929/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6662252927/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1350487071/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp141 rp142 h1 h2
  have hx14 : (3164639/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3178017/1048576) := imul_nn (3164639/1048576) (3178017/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3097/1024) (6689/1048576) (by norm_num) hx14
  have hc14 : (-621180143/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9923764459/10000000000) := cos_encl2 _ (3097/1024) (isub (-621180143/625000000) (-9923764459/10000000000) (imul_py (-993142441/1000000000) (-9931222337/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-3728939/5000000000) (3728939/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (552864271/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232459977/10000000000) := sin_encl2 _ (3097/1024) (iadd (552864271/5000000000) (1232459977/10000000000) (imul_nn (233816473/2000000000) (584553077/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63353823/10000000000) (63353823/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2496959037/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1233794269/5000000000) := imul_px (-2496959037/10000000000) (-1233794269/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (6873609/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (77408153/2500000000) := imul_nn (6873609/250000000) (77408153/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-6766427941/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6284179467/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6717241799/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34071809387/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp143 rp144 h1 h2
  have hx15 : (811861/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (815275/262144) := imul_nn (811861/262144) (815275/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1589/512) (1707/262144) (by norm_num) hx15
  have hc15 : (-1999046087/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9990060859/10000000000) := cos_encl2 _ (1589/512) (isub (-1999046087/2000000000) (-9990060859/10000000000) (imul_py (-1249093947/1250000000) (-4996269859/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2478859/10000000000) (2478859/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (315600527/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (89149593/2000000000) := sin_encl2 _ (1589/512) (iadd (315600527/10000000000) (89149593/2000000000) (imul_nn (38067021/1000000000) (190339141/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-65069683/10000000000) (65069683/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2422048421/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2395319821/10000000000) := imul_px (-2422048421/10000000000) (-2395319821/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (7567163/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (54006917/5000000000) := imul_nn (7567163/1000000000) (54006917/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4594238181/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1084937411/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (53859009/16000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34179823221/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (820483917/2000000000) (4378883267/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (9625193991/2500000000) (39253390731/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-7266145263/2000000000) (-7185959463/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (3136234617/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (7702476683/10000000000) := iadd (3136234617/5000000000) (7702476683/10000000000) (iadd (42603195549/10000000000) (21816136999/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5276195411/5000000000) (-992717731/1000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-4072205501/2500000000) (-1988812283/1250000000) hM hI15 (by norm_num)
  have f3 := icmul (22701489/200000000) (162020751/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (934474983/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1306642561/2500000000) := isub (934474983/2500000000) (1306642561/2500000000) (isub (2679053721/5000000000) (3180822347/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3136234617/5000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (934474983/2500000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (67/128) (135/256) (147/128) (2032731/8388608) (3136234617/5000000000) (934474983/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp145 rp146 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2420156733/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (9739503/20000000) := imul_nn (2420156733/5000000000) (9739503/20000000) hp2 hc2 (by norm_num)
  have hi2 : (616109493/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (619782777/1250000000) := imul_nn (616109493/1250000000) (619782777/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7420156733/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (29739503/20000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (616109493/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (619782777/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp147 rp148 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (423832017/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1731850269/10000000000) := imul_nn (423832017/2500000000) (1731850269/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2652720509/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1067538217/2000000000) := imul_nn (2652720509/5000000000) (1067538217/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (8267820767/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16601601769/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5117158481/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10295953301/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp149 rp150 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-10283883/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-70753833/10000000000) := imul_px (-10283883/1000000000) (-70753833/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (957384453/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4813516679/10000000000) := imul_nn (957384453/2000000000) (4813516679/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1027050169/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (258294499/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15021239227/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (755473499/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp151 rp152 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1173904079/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-226868097/2000000000) := imul_px (-1173904079/10000000000) (-226868097/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (511206493/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4124583001/10000000000) := imul_nn (511206493/1250000000) (4124583001/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (122071189/80000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15396507451/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19110891171/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19234052981/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-455053687/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-444376349/2500000000) := imul_px (-455053687/2500000000) (-444376349/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3410849159/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3450679093/10000000000) := imul_nn (3410849159/10000000000) (3450679093/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13438683877/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2723800411/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2252174033/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11342366037/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp155 rp156 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-17253937/78125000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2164898019/10000000000) := imul_px (-17253937/78125000) (-2164898019/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (560214053/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1421722031/5000000000) := imul_nn (560214053/2000000000) (1421722031/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11230179941/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2863526009/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5064562119/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3191022017/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp157 rp158 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2436309111/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2394057821/10000000000) := imul_px (-2436309111/10000000000) (-2394057821/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1133221657/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (230891701/1000000000) := imul_nn (1133221657/5000000000) (230891701/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (879387083/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1812009243/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27589253909/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13918546573/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp159 rp160 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-7993809/31250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2516824263/10000000000) := imul_px (-7993809/31250000) (-2516824263/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (901870543/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (923187477/5000000000) := imul_nn (901870543/5000000000) (923187477/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (124717039/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (102237843/156250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5878598999/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (296834681/100000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp161 rp162 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1305163519/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-32138737/125000000) := imul_px (-1305163519/5000000000) (-32138737/125000000) hp10 hc10 (by norm_num)
  have hi10 : (1402684893/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (180552371/1250000000) := imul_nn (1402684893/10000000000) (180552371/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (226595307/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (248257687/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1924729993/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7781971767/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp163 rp164 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-522833511/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2577334001/10000000000) := imul_px (-522833511/2000000000) (-2577334001/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1057750769/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1097907649/10000000000) := imul_nn (1057750769/10000000000) (1097907649/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1011357357/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1394788991/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31853430657/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32225794717/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp165 rp166 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-258653379/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-638044141/2500000000) := imul_px (-258653379/1000000000) (-638044141/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (757178841/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (795731501/10000000000) := imul_nn (757178841/10000000000) (795731501/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1575176433/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1157387573/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16305304749/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16510763109/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp167 rp168 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1268117803/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-626123749/2500000000) := imul_px (-1268117803/5000000000) (-626123749/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (249148547/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (534893183/10000000000) := imul_nn (249148547/5000000000) (534893183/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4111412039/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3661882569/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1034653331/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33556419401/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp169 rp170 h1 h2
  have hx14 : (3164639/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3178017/1048576) := imul_nn (3164639/1048576) (3178017/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3097/1024) (6689/1048576) (by norm_num) hx14
  have hc14 : (-621180143/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9923764459/10000000000) := cos_encl2 _ (3097/1024) (isub (-621180143/625000000) (-9923764459/10000000000) (imul_py (-993142441/1000000000) (-9931222337/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-3728939/5000000000) (3728939/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (552864271/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232459977/10000000000) := sin_encl2 _ (3097/1024) (iadd (552864271/5000000000) (1232459977/10000000000) (imul_nn (233816473/2000000000) (584553077/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63353823/10000000000) (63353823/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2471350617/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-488456221/2000000000) := imul_px (-2471350617/10000000000) (-488456221/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (68031137/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (76614267/2500000000) := imul_nn (68031137/2500000000) (76614267/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-205711333/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3052081837/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1669051557/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33862876469/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (1430663361/5000000000) (388922989/1250000000) hM hS14 (by norm_num)
  have e2 := imul_nn (19089777183/5000000000) (7777879439/2000000000) hT hI14 (by norm_num)
  have e3 := icmul (-17299454319/5000000000) (-3419193547/1000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (128839449/200000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (7808845637/10000000000) := iadd (128839449/200000000) (7808845637/10000000000) (iadd (641263767/156250000) (42000781107/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-236246609/312500000) (-3490818601/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-16005500207/10000000000) (-7823679173/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (476217959/1250000000) (536299869/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1898533953/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5214119333/10000000000) := isub (1898533953/5000000000) (5214119333/10000000000) (isub (4043733429/5000000000) (1804772601/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (128839449/200000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1898533953/5000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (135/256) (17/32) (147/128) (4171735/16777216) (128839449/200000000) (1898533953/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp117 rp118 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt92.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt92.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt92.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt92.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (483562143/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4866828781/10000000000) := imul_nn (483562143/1000000000) (4866828781/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1239508953/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4989130361/10000000000) := imul_nn (1239508953/2500000000) (4989130361/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1483562143/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14866828781/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1239508953/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4989130361/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp119 rp120 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt93.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt93.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt93.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt93.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (167686751/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (428204089/2500000000) := imul_nn (167686751/1000000000) (428204089/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (533675653/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (167775841/312500000) := imul_nn (533675653/1000000000) (167775841/312500000) hp3 hs3 (by norm_num)
  have hS3 : (825624447/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16579645137/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5147396171/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10357957273/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp121 rp122 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt94.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt94.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt94.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt94.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-134416307/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-25346951/2500000000) := imul_px (-134416307/10000000000) (-25346951/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (240607827/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (483910951/1000000000) := imul_nn (240607827/500000000) (483910951/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (16378072633/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16478257333/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7553474441/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15197066783/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp123 rp124 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt95.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt95.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt95.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt95.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1211198013/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1172080861/10000000000) := imul_px (-1211198013/10000000000) (-1172080861/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4106855331/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4141952397/10000000000) := imul_nn (4106855331/10000000000) (4141952397/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (758343731/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1913272059/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19213804213/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (966950959/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp125 rp126 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt96.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt96.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt96.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt96.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-930654333/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-363781683/2000000000) := imul_px (-930654333/5000000000) (-363781683/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (42747/125000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (864912823/2500000000) := imul_nn (42747/125000) (864912823/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (6652782977/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13487268057/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22633564213/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2849833809/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp127 rp128 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt97.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt97.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt97.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt97.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-225120333/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-220814049/1000000000) := imul_px (-225120333/1000000000) (-220814049/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (700545093/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2844276581/10000000000) := imul_nn (700545093/2500000000) (2844276581/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10795276/9765625) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11279127567/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5087148917/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25642947053/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp129 rp130 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt98.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt98.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt98.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt98.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-123929977/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2435974341/10000000000) := imul_px (-123929977/500000000) (-2435974341/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2260983263/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1151959871/5000000000) := imul_nn (2260983263/10000000000) (1151959871/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2143940771/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4421576613/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3462090981/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5589373359/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp131 rp132 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt99.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt99.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt99.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt99.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1299416039/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-102289367/400000000) := imul_px (-1299416039/5000000000) (-102289367/400000000) hp9 hc9 (by norm_num)
  have hi9 : (448211679/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (459014269/2500000000) := imul_nn (448211679/2500000000) (459014269/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2988465503/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6285919051/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7372393641/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29782923871/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp133 rp134 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt100.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt100.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt100.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt100.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2649028149/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2609768043/10000000000) := imul_px (-2649028149/10000000000) (-2609768043/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (693686111/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (714564413/5000000000) := imul_nn (693686111/5000000000) (714564413/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3327902857/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (114879719/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15438473393/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31212052697/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp135 rp136 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt101.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt101.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt101.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt101.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-106028641/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1306872073/5000000000) := imul_px (-106028641/400000000) (-1306872073/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (6489097/62500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (13483789/125000000) := imul_nn (6489097/62500000) (13483789/125000000) hp11 hs11 (by norm_num)
  have hS11 : (42324177/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (531203431/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15957601153/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32290755817/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp137 rp138 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt102.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-262026841/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-103433741/400000000) := imul_px (-262026841/1000000000) (-103433741/400000000) hp12 hc12 (by norm_num)
  have hi12 : (147093383/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (774220751/10000000000) := imul_nn (147093383/2000000000) (774220751/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-971540789/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1523436663/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32650669221/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4133122071/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp139 rp140 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt103.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt103.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt103.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt103.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2567699349/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2536147459/10000000000) := imul_px (-2567699349/10000000000) (-2536147459/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (472786609/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (508576043/10000000000) := imul_nn (472786609/10000000000) (508576043/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4510780927/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2029792061/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3312345583/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33573552611/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp141 rp142 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt104.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt104.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt104.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt104.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1250134119/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2471297121/10000000000) := imul_px (-1250134119/5000000000) (-2471297121/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (121851277/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (277801523/10000000000) := imul_nn (121851277/5000000000) (277801523/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1402209833/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6530881243/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2085447399/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16925677067/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp143 rp144 h1 h2
  have hx15 : (1630379/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1637205/524288) := imul_nn (1630379/524288) (1637205/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3191/1024) (3413/524288) (by norm_num) hx15
  have hc15 : (-9998431133/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-249872877/250000000) := cos_encl2 _ (3191/1024) (isub (-9998431133/10000000000) (-249872877/250000000) (imul_py (-1249597377/1250000000) (-9996567197/10000000000) pt105.1 hd15.1 (by norm_num)) (imul_px (-1652117/10000000000) (1652117/10000000000) pt105.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (188707689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1275467/40000000) := sin_encl2 _ (3191/1024) (iadd (188707689/10000000000) (1275467/40000000) (imul_nn (25378453/1000000000) (253789909/10000000000) pt105.2 hd15.1 (by norm_num)) (imul_nx (-65076841/10000000000) (65076841/10000000000) pt105.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-151426501/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2396483719/10000000000) := imul_px (-151426501/625000000) (-2396483719/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (45246497/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (3090717/400000000) := imul_nn (45246497/10000000000) (3090717/400000000) hp15 hs15 (by norm_num)
  have hS15 : (-9433873181/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4463682481/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (33412404881/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33928622059/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp171 rp172 h1 h2
  have hx16 : (1669185/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1676223/524288) := imul_nn (1669185/524288) (1676223/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3267/1024) (3519/524288) (by norm_num) hx16
  have hc16 : (-9991353711/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4992287743/5000000000) := cos_encl2 _ (3267/1024) (isub (-9991353711/10000000000) (-4992287743/5000000000) (imul_py (-9988077091/10000000000) (-4993926053/5000000000) pt106.1 hd16.1 (by norm_num)) (imul_nx (-163831/500000000) (163831/500000000) pt106.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-138803951/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-21056283/500000000) := sin_encl2 _ (3267/1024) (iadd (-138803951/2500000000) (-21056283/500000000) (imul_py (-488176231/10000000000) (-488165233/10000000000) pt106.2 hd16.1 (by norm_num)) (imul_nx (-67039573/10000000000) (67039573/10000000000) pt106.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-585171379/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2313898107/10000000000) := imul_px (-585171379/2500000000) (-2313898107/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-130071023/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-97594721/10000000000) := imul_px (-130071023/10000000000) (-97594721/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11774558697/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11241263069/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16641166929/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16915513669/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (5313253247/10000000000) (561131313/1000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (3822268029/1000000000) (195057017/50000000) hT hI16 (by norm_num)
  have e3 := icmul (-585171379/156250000) (-2313898107/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (6084965281/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (3800173409/5000000000) := iadd (6084965281/10000000000) (3800173409/5000000000) (iadd (43535933537/10000000000) (4462271653/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6788768999/5000000000) (-2581977611/2000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-8061299483/5000000000) (-1966387889/1250000000) hM hI16 (by norm_num)
  have f3 := icmul (-130071023/625000000) (-97594721/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (74301613/200000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5293847279/10000000000) := isub (74301613/200000000) (5293847279/10000000000) (isub (1076782557/5000000000) (3212710911/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6084965281/10000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (74301613/200000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (67/128) (135/256) (369/320) (3930417/16777216) (6084965281/10000000000) (74301613/200000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp145 rp146 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt92.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt92.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt92.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt92.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (964509269/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4853669043/10000000000) := imul_nn (964509269/2000000000) (4853669043/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4944629729/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (199025597/400000000) := imul_nn (4944629729/10000000000) (199025597/400000000) hp2 hs2 (by norm_num)
  have hS2 : (2964509269/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14853669043/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4944629729/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (199025597/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp147 rp148 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt93.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt93.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt93.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt93.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (834843351/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1705481629/10000000000) := imul_nn (834843351/5000000000) (1705481629/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5313903069/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5345836193/10000000000) := imul_nn (5313903069/10000000000) (5345836193/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16492233047/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1034946917/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5129266399/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5160738059/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp149 rp150 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt94.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt94.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt94.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt94.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-66845191/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-100840253/10000000000) := imul_px (-66845191/5000000000) (-100840253/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2393084107/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4812975543/10000000000) := imul_nn (2393084107/5000000000) (4812975543/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3271708533/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16458310419/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3761175253/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15134451661/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp151 rp152 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt95.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt95.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt95.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt95.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-150450901/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-29118381/250000000) := imul_px (-150450901/1250000000) (-29118381/250000000) hp5 hc5 (by norm_num)
  have hi5 : (2040558501/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4115994007/10000000000) := imul_nn (2040558501/5000000000) (4115994007/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15154935457/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15293575179/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9562909007/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4812611417/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt96.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt96.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt96.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt96.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-369665377/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-903111107/5000000000) := imul_px (-369665377/2000000000) (-903111107/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3395908463/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3435521799/10000000000) := imul_nn (3395908463/10000000000) (3435521799/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3326652143/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2697470593/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22521726477/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22685967467/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp155 rp156 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt97.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt97.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt97.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt97.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2234156419/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1095709753/5000000000) := imul_px (-2234156419/10000000000) (-1095709753/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (347620133/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2822738709/10000000000) := imul_nn (347620133/1250000000) (2822738709/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11072452153/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11295933459/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25302687541/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (199286767/78125000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp157 rp158 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt98.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt98.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt98.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt98.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-122927391/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-48325351/200000000) := imul_px (-122927391/500000000) (-48325351/200000000) hp8 hc8 (by norm_num)
  have hi8 : (560673033/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2285281171/10000000000) := imul_nn (560673033/2500000000) (2285281171/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8613904333/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8879665909/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27545379673/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27793987347/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp159 rp160 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt99.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt99.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt99.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt99.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2576621879/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2535379481/10000000000) := imul_px (-2576621879/10000000000) (-2535379481/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (222190581/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (910182861/5000000000) := imul_nn (222190581/1250000000) (910182861/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3018641227/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1586071607/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29322904321/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29614353069/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp161 rp162 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt100.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt100.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt100.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt100.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2625308243/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2586399641/10000000000) := imul_px (-2625308243/10000000000) (-2586399641/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (274989881/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1416332133/10000000000) := imul_nn (274989881/2000000000) (1416332133/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3411974211/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3757886787/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15348926863/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15515342601/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp163 rp164 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt101.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt101.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt101.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt101.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1313001771/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-80917999/312500000) := imul_px (-1313001771/5000000000) (-80917999/312500000) hp11 hc11 (by norm_num)
  have hi11 : (128571971/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1068646429/10000000000) := imul_nn (128571971/1250000000) (1068646429/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (785970669/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1168510819/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15863214747/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32099331631/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp165 rp166 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt102.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1297478901/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-160054041/625000000) := imul_px (-1297478901/5000000000) (-160054041/625000000) hp12 hc12 (by norm_num)
  have hi12 : (728362413/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (766742129/10000000000) := imul_nn (728362413/10000000000) (766742129/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1808987133/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1392353837/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32454791907/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (205412961/62500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp167 rp168 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt103.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt103.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt103.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt103.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-158881297/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2510864267/10000000000) := imul_px (-158881297/625000000) (-2510864267/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (58509167/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (50350581/1000000000) := imul_nn (58509167/1250000000) (50350581/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-870217577/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-487902263/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32922865243/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3336957957/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp169 rp170 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt104.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt104.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt104.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt104.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2474625879/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1222975827/5000000000) := imul_px (-2474625879/10000000000) (-1222975827/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (60300789/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (137476217/5000000000) := imul_nn (60300789/2500000000) (137476217/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1706428441/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3174584879/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33164068399/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8411133001/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (744043331/2500000000) (201638517/625000000) hM hS14 (by norm_num)
  have e2 := imul_nn (38086859801/10000000000) (4849543871/1250000000) hT hI14 (by norm_num)
  have e3 := icmul (-17322381153/5000000000) (-8560830789/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6418270819/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (1944811021/2500000000) := iadd (6418270819/10000000000) (1944811021/2500000000) (iadd (65700853/16000000) (1050564181/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1574180237/2000000000) (-7291624643/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-15902298331/10000000000) (-7772828531/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (422105523/1250000000) (962333519/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3825421801/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (40889293/78125000) := isub (3825421801/10000000000) (40889293/78125000) (isub (7674755877/10000000000) (1076334211/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6418270819/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3825421801/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (135/256) (17/32) (369/320) (4171735/16777216) (6418270819/10000000000) (3825421801/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (183/160) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (147/128) with g2 | g2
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
    rcases le_total t (147/128) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (183/160) ≤ |s.im| → |s.im| ≤ (369/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c67
end EM

#print axioms EM.RB_T120_c67.zeta_ne_zero_rect
