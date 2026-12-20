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

namespace RB_T120_c69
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

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3264213701/10000000000) ≤ Real.cos (317/256) ∧ Real.cos (317/256) ≤ (1632106851/5000000000)) ∧ ((9452243591/10000000000) ≤ Real.sin (317/256) ∧ Real.sin (317/256) ≤ (1181530449/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((39039831/5000000000) ≤ Real.cos (3201/2048) ∧ Real.cos (3201/2048) ≤ (78079663/10000000000)) ∧ ((9999695173/10000000000) ≤ Real.sin (3201/2048) ∧ Real.sin (3201/2048) ≤ (4999847587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1206265081/5000000000) ≤ Real.cos (929/512) ∧ Real.cos (929/512) ≤ (-2412530161/10000000000)) ∧ ((4852311259/5000000000) ≤ Real.sin (929/512) ∧ Real.sin (929/512) ≤ (9704622519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5835158631/10000000000) ≤ Real.cos (4493/2048) ∧ Real.cos (4493/2048) ≤ (-583515863/1000000000)) ∧ ((126890897/156250000) ≤ Real.sin (4493/2048) ∧ Real.sin (4493/2048) ≤ (8121017409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6986021261/10000000000) ≤ Real.cos (4801/2048) ∧ Real.cos (4801/2048) ≤ (-349301063/500000000)) ∧ ((7155103559/10000000000) ≤ Real.sin (4801/2048) ∧ Real.sin (4801/2048) ≤ (178877589/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-983999243/1250000000) ≤ Real.cos (5073/2048) ∧ Real.cos (5073/2048) ≤ (-7871993943/10000000000)) ∧ ((1541746399/2500000000) ≤ Real.sin (5073/2048) ∧ Real.sin (5073/2048) ≤ (6166985597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8546658049/10000000000) ≤ Real.cos (1329/512) ∧ Real.cos (1329/512) ≤ (-33385383/39062500)) ∧ ((2595892727/5000000000) ≤ Real.sin (1329/512) ∧ Real.sin (1329/512) ≤ (1038357091/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2263508219/2500000000) ≤ Real.cos (173/64) ∧ Real.cos (173/64) ≤ (-72432263/80000000)) ∧ ((169821029/400000000) ≤ Real.sin (173/64) ∧ Real.sin (173/64) ≤ (2122762863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-589154287/625000000) ≤ Real.cos (5737/2048) ∧ Real.cos (5737/2048) ≤ (-9426468591/10000000000)) ∧ ((1668958499/5000000000) ≤ Real.sin (5737/2048) ∧ Real.sin (5737/2048) ≤ (3337916999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4844573129/5000000000) ≤ Real.cos (2961/1024) ∧ Real.cos (2961/1024) ≤ (-9689146257/10000000000)) ∧ ((309244159/1250000000) ≤ Real.sin (2961/1024) ∧ Real.sin (2961/1024) ≤ (2473953273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-2465429241/2500000000) ≤ Real.cos (6093/2048) ∧ Real.cos (6093/2048) ≤ (-9861716963/10000000000)) ∧ ((1657268397/10000000000) ≤ Real.sin (6093/2048) ∧ Real.sin (6093/2048) ≤ (828634199/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((3538114591/5000000000) ≤ Real.cos (1607/2048) ∧ Real.cos (1607/2048) ≤ (7076229183/10000000000)) ∧ ((7065902671/10000000000) ≤ Real.sin (1607/2048) ∧ Real.sin (1607/2048) ≤ (441618917/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((128535919/400000000) ≤ Real.cos (2547/2048) ∧ Real.cos (2547/2048) ≤ (401674747/1250000000)) ∧ ((9469639563/10000000000) ≤ Real.sin (2547/2048) ∧ Real.sin (2547/2048) ≤ (2367409891/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((14603887/10000000000) ≤ Real.cos (1607/1024) ∧ Real.cos (1607/1024) ≤ (912743/625000000)) ∧ ((1249998667/1250000000) ≤ Real.sin (1607/1024) ∧ Real.sin (1607/1024) ≤ (9999989337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-620885899/2500000000) ≤ Real.cos (3731/2048) ∧ Real.cos (3731/2048) ≤ (-496708719/2000000000)) ∧ ((15135457/15625000) ≤ Real.sin (3731/2048) ∧ Real.sin (3731/2048) ≤ (9686692481/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-552160137/1250000000) ≤ Real.cos (2077/1024) ∧ Real.cos (2077/1024) ≤ (-883456219/2000000000)) ∧ ((1794297943/2000000000) ≤ Real.sin (2077/1024) ∧ Real.sin (2077/1024) ≤ (2242872429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-5906308467/10000000000) ≤ Real.cos (4511/2048) ∧ Real.cos (4511/2048) ≤ (-2953154233/5000000000)) ∧ ((504338677/625000000) ≤ Real.sin (4511/2048) ∧ Real.sin (4511/2048) ≤ (8069418833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-7055561091/10000000000) ≤ Real.cos (4821/2048) ∧ Real.cos (4821/2048) ≤ (-705556109/1000000000)) ∧ ((7086540601/10000000000) ≤ Real.sin (4821/2048) ∧ Real.sin (4821/2048) ≤ (3543270301/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-7934814691/10000000000) ≤ Real.cos (2547/1024) ∧ Real.cos (2547/1024) ≤ (-793481469/1000000000)) ∧ ((6085944119/10000000000) ≤ Real.sin (2547/1024) ∧ Real.sin (2547/1024) ≤ (152148603/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-1720386999/2000000000) ≤ Real.cos (2669/1024) ∧ Real.cos (2669/1024) ≤ (-4300967497/5000000000)) ∧ ((1274919467/2500000000) ≤ Real.sin (2669/1024) ∧ Real.sin (2669/1024) ≤ (5099677869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-9101140161/10000000000) ≤ Real.cos (5559/2048) ∧ Real.cos (5559/2048) ≤ (-28441063/31250000)) ∧ ((2071789551/5000000000) ≤ Real.sin (5559/2048) ∧ Real.sin (5559/2048) ≤ (4143579103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-1892987331/2000000000) ≤ Real.cos (5761/2048) ∧ Real.cos (5761/2048) ≤ (-4732468327/5000000000)) ∧ ((3227223903/10000000000) ≤ Real.sin (5761/2048) ∧ Real.sin (5761/2048) ≤ (100850747/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-2429655811/2500000000) ≤ Real.cos (5947/2048) ∧ Real.cos (5947/2048) ≤ (-9718623243/10000000000)) ∧ ((2355496177/10000000000) ≤ Real.sin (5947/2048) ∧ Real.sin (5947/2048) ≤ (1177748089/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-4940606021/5000000000) ≤ Real.cos (3059/1024) ∧ Real.cos (3059/1024) ≤ (-9881212041/10000000000)) ∧ ((98353/640000) ≤ Real.sin (3059/1024) ∧ Real.sin (3059/1024) ≤ (768382813/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-9971010031/10000000000) ≤ Real.cos (3139/1024) ∧ Real.cos (3139/1024) ≤ (-997101003/1000000000)) ∧ ((760893531/10000000000) ≤ Real.sin (3139/1024) ∧ Real.sin (3139/1024) ≤ (190223383/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 69 128 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 68 128 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((352601843/500000000) ≤ Real.cos (807/1024) ∧ Real.cos (807/1024) ≤ (7052036861/10000000000)) ∧ ((22156399/31250000) ≤ Real.sin (807/1024) ∧ Real.sin (807/1024) ≤ (7090047681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((1581244773/5000000000) ≤ Real.cos (1279/1024) ∧ Real.cos (1279/1024) ≤ (3162489547/10000000000)) ∧ ((2371690587/2500000000) ≤ Real.sin (1279/1024) ∧ Real.sin (1279/1024) ≤ (9486762349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-1954899/400000000) ≤ Real.cos (3227/2048) ∧ Real.cos (3227/2048) ≤ (-24436237/5000000000)) ∧ ((9999880573/10000000000) ≤ Real.sin (3227/2048) ∧ Real.sin (3227/2048) ≤ (4999940287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-3998663/15625000) ≤ Real.cos (3747/2048) ∧ Real.cos (3747/2048) ≤ (-2559144319/10000000000)) ∧ ((483349719/500000000) ≤ Real.sin (3747/2048) ∧ Real.sin (3747/2048) ≤ (9666994381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-2245799217/5000000000) ≤ Real.cos (4171/2048) ∧ Real.cos (4171/2048) ≤ (-4491598433/10000000000)) ∧ ((8934514173/10000000000) ≤ Real.sin (4171/2048) ∧ Real.sin (4171/2048) ≤ (4467257087/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-747614499/1250000000) ≤ Real.cos (2265/1024) ∧ Real.cos (2265/1024) ≤ (-5980915991/10000000000)) ∧ ((8014277503/10000000000) ≤ Real.sin (2265/1024) ∧ Real.sin (2265/1024) ≤ (62611543/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-7124428057/10000000000) ≤ Real.cos (4841/2048) ∧ Real.cos (4841/2048) ≤ (-890553507/1250000000)) ∧ ((3508650911/5000000000) ≤ Real.sin (4841/2048) ∧ Real.sin (4841/2048) ≤ (7017301823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-3998400579/5000000000) ≤ Real.cos (5115/2048) ∧ Real.cos (5115/2048) ≤ (-7996801157/10000000000)) ∧ ((1501065689/2500000000) ≤ Real.sin (5115/2048) ∧ Real.sin (5115/2048) ≤ (6004262757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-8656219333/10000000000) ≤ Real.cos (335/128) ∧ Real.cos (335/128) ≤ (-2164054833/2500000000)) ∧ ((5006981811/10000000000) ≤ Real.sin (335/128) ∧ Real.sin (335/128) ≤ (1251745453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-9147099591/10000000000) ≤ Real.cos (2791/1024) ∧ Real.cos (2791/1024) ≤ (-914709959/1000000000)) ∧ ((2020554941/5000000000) ≤ Real.sin (2791/1024) ∧ Real.sin (2791/1024) ≤ (4041109883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-9502104921/10000000000) ≤ Real.cos (5785/2048) ∧ Real.cos (5785/2048) ≤ (-237552623/250000000)) ∧ ((1558043811/5000000000) ≤ Real.sin (5785/2048) ∧ Real.sin (5785/2048) ≤ (3116087623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-4872779383/5000000000) ≤ Real.cos (5971/2048) ∧ Real.cos (5971/2048) ≤ (-1949111753/2000000000)) ∧ ((224144693/1000000000) ≤ Real.sin (5971/2048) ∧ Real.sin (5971/2048) ≤ (2241446931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-9899924967/10000000000) ≤ Real.cos (3) ∧ Real.cos (3) ≤ (-4949962483/5000000000)) ∧ ((17640001/125000000) ≤ Real.sin (3) ∧ Real.sin (3) ≤ (1411200081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-1995973209/2000000000) ≤ Real.cos (197/64) ∧ Real.cos (197/64) ≤ (-2494966511/2500000000)) ∧ ((634250527/10000000000) ≤ Real.sin (197/64) ∧ Real.sin (197/64) ≤ (19820329/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((3515617501/5000000000) ≤ Real.cos (405/512) ∧ Real.cos (405/512) ≤ (7031235003/10000000000)) ∧ ((444417343/625000000) ≤ Real.sin (405/512) ∧ Real.sin (405/512) ≤ (7110677489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((3116129949/10000000000) ≤ Real.cos (321/256) ∧ Real.cos (321/256) ≤ (62322599/200000000)) ∧ ((59388069/62500000) ≤ Real.sin (321/256) ∧ Real.sin (321/256) ≤ (9502091041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-2629878227/10000000000) ≤ Real.cos (1881/1024) ∧ Real.cos (1881/1024) ≤ (-1314939113/5000000000)) ∧ ((9647991527/10000000000) ≤ Real.sin (1881/1024) ∧ Real.sin (1881/1024) ≤ (1205998941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-4565606289/10000000000) ≤ Real.cos (1047/512) ∧ Real.cos (1047/512) ≤ (-285350393/625000000)) ∧ ((8896923019/10000000000) ≤ Real.sin (1047/512) ∧ Real.sin (1047/512) ≤ (444846151/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-6055008749/10000000000) ≤ Real.cos (4549/2048) ∧ Real.cos (4549/2048) ≤ (-1513752187/2500000000)) ∧ ((7958446397/10000000000) ≤ Real.sin (4549/2048) ∧ Real.sin (4549/2048) ≤ (3979223199/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-7192615589/10000000000) ≤ Real.cos (4861/2048) ∧ Real.cos (4861/2048) ≤ (-1798153897/2500000000)) ∧ ((6947393827/10000000000) ≤ Real.sin (4861/2048) ∧ Real.sin (4861/2048) ≤ (1736848457/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-2014486707/2500000000) ≤ Real.cos (321/128) ∧ Real.cos (321/128) ≤ (-8057946827/10000000000)) ∧ ((2960975047/5000000000) ≤ Real.sin (321/128) ∧ Real.sin (321/128) ≤ (1184390019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-4355951517/5000000000) ≤ Real.cos (5383/2048) ∧ Real.cos (5383/2048) ≤ (-8711903033/10000000000)) ∧ ((4909454709/10000000000) ≤ Real.sin (5383/2048) ∧ Real.sin (5383/2048) ≤ (490945471/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-919190537/1000000000) ≤ Real.cos (5605/2048) ∧ Real.cos (5605/2048) ≤ (-9191905369/10000000000)) ∧ ((3938130989/10000000000) ≤ Real.sin (5605/2048) ∧ Real.sin (5605/2048) ≤ (393813099/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-9537968287/10000000000) ≤ Real.cos (5809/2048) ∧ Real.cos (5809/2048) ≤ (-4768984143/5000000000)) ∧ ((3004523417/10000000000) ≤ Real.sin (5809/2048) ∧ Real.sin (5809/2048) ≤ (1502261709/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-76345261/78125000) ≤ Real.cos (1499/512) ∧ Real.cos (1499/512) ≤ (-9772193407/10000000000)) ∧ ((1061159273/5000000000) ≤ Real.sin (1499/512) ∧ Real.sin (1499/512) ≤ (2122318547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-9916413509/10000000000) ≤ Real.cos (6169/2048) ∧ Real.cos (6169/2048) ≤ (-2479103377/2500000000)) ∧ ((1290249247/10000000000) ≤ Real.sin (6169/2048) ∧ Real.sin (6169/2048) ≤ (40320289/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-624194601/625000000) ≤ Real.cos (3165/1024) ∧ Real.cos (3165/1024) ≤ (-1997422723/2000000000)) ∧ ((507505301/10000000000) ≤ Real.sin (3165/1024) ∧ Real.sin (3165/1024) ≤ (253752651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-4998682369/5000000000) ≤ Real.cos (6481/2048) ∧ Real.cos (6481/2048) ≤ (-9997364737/10000000000)) ∧ ((-22956111/1000000000) ≤ Real.sin (6481/2048) ∧ Real.sin (6481/2048) ≤ (-229561109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 69 128 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 68 128 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (243894847/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (123045941/250000000) := imul_nn (243894847/500000000) (123045941/250000000) hp2 hc2 (by norm_num)
  have hi2 : (1209362829/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2440658821/5000000000) := imul_nn (1209362829/2500000000) (2440658821/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (743894847/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (373045941/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1209362829/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2440658821/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (89537151/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1835796807/10000000000) := imul_nn (89537151/500000000) (1835796807/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2611461307/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (329887043/625000000) := imul_nn (2611461307/5000000000) (329887043/625000000) hp3 hs3 (by norm_num)
  have hS3 : (416715999/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16757634447/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1006037393/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1015951033/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (5210729/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (53699253/10000000000) := imul_nn (5210729/2500000000) (53699253/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2368070251/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2393999653/5000000000) := imul_nn (2368070251/5000000000) (2393999653/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4172370719/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (168113337/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (115597769/78125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3736877409/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1041825029/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-997534041/10000000000) := imul_px (-1041825029/10000000000) (-997534041/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1017917277/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (826218427/2000000000) := imul_nn (1017917277/2500000000) (826218427/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (15647657847/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15813799659/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (943409177/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19078601771/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-845631493/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-819156619/5000000000) := imul_px (-845631493/5000000000) (-819156619/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (684345457/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (871095451/2500000000) := imul_nn (684345457/2000000000) (871095451/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (13956394861/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14175486421/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (891596433/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (902519343/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-208893671/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2030661769/10000000000) := imul_px (-208893671/1000000000) (-2030661769/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2835149837/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (289811787/1000000000) := imul_nn (2835149837/10000000000) (289811787/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (11867458151/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3036206163/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12562530331/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5092220289/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1163052193/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2265823451/10000000000) := imul_px (-1163052193/5000000000) (-2265823451/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (464241519/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1190924753/5000000000) := imul_nn (464241519/2000000000) (1190924753/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1908270753/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9879001201/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27446268257/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27842950951/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1229901339/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1199191601/5000000000) := imul_px (-1229901339/5000000000) (-1199191601/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (46852519/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1931925837/10000000000) := imul_nn (46852519/250000000) (1931925837/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7081551087/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7480617999/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29320369017/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7443719197/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2523450543/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1230959923/5000000000) := imul_px (-2523450543/10000000000) (-1230959923/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1486956251/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1541631421/10000000000) := imul_nn (1486956251/10000000000) (1541631421/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (71220321/156250000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5018698153/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7701831317/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31316508209/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-15872721/62500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-24790587/100000000) := imul_px (-15872721/62500000) (-24790587/100000000) hp11 hc11 (by norm_num)
  have hi11 : (1151308887/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (601108637/5000000000) := imul_nn (1151308887/10000000000) (601108637/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (63077037/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2539639453/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6391726831/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32518725483/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2931159/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2943529/1048576) := imul_nn (2931159/1048576) (2943529/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5737/2048) (6185/1048576) (by norm_num) hx12
  have hc12 : (-1889231443/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1881323197/2000000000) := cos_encl2 _ (5737/2048) (isub (-1889231443/2000000000) (-1881323197/2000000000) (imul_py (-589154287/625000000) (-294572019/312500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19688623/10000000000) (19688623/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (656451427/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (678703759/2000000000) := sin_encl2 _ (5737/2048) (iadd (656451427/2000000000) (678703759/2000000000) (imul_nn (3337858931/10000000000) (3337916999/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-13900449/2500000000) (13900449/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1261567123/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2464262809/10000000000) := imul_px (-1261567123/5000000000) (-2464262809/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (214964239/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (906432457/10000000000) := imul_nn (214964239/2500000000) (906432457/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-252334531/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (18844161/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32818491111/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1671257897/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3025737/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3038391/1048576) := imul_nn (3025737/1048576) (3038391/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2961/1024) (6327/1048576) (by norm_num) hx13
  have hc13 : (-9704073839/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1934808459/2000000000) := cos_encl2 _ (2961/1024) (isub (-9704073839/10000000000) (-1934808459/2000000000) (imul_py (-4844573129/5000000000) (-2422242469/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-14927581/10000000000) (14927581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2415444921/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (633104147/2500000000) := sin_encl2 _ (2961/1024) (iadd (2415444921/10000000000) (633104147/2500000000) (imul_nn (618477059/2500000000) (2473953273/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11692663/2000000000) (11692663/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2484116639/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1213647673/5000000000) := imul_px (-2484116639/10000000000) (-1213647673/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (606054639/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (648265697/10000000000) := imul_nn (606054639/10000000000) (648265697/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2988785701/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1175959351/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (133698183/40000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34073423637/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3113101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3126131/1048576) := imul_nn (3113101/1048576) (3126131/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6093/2048) (6515/1048576) (by norm_num) hx14
  have hc14 : (-1974402777/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2462807423/2500000000) := cos_encl2 _ (6093/2048) (isub (-1974402777/2000000000) (-2462807423/2500000000) (imul_py (-2465429241/2500000000) (-9861526613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10296921/10000000000) (10296921/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (199495463/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (859270551/5000000000) := sin_encl2 _ (6093/2048) (iadd (199495463/1250000000) (859270551/5000000000) (imul_nn (207154551/1250000000) (828634199/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-478693/78125000) (478693/78125000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-242954801/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1187478021/5000000000) := imul_px (-242954801/1000000000) (-1187478021/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (384758427/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (105735217/2500000000) := imul_nn (384758427/10000000000) (105735217/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-5418333711/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-590859343/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33809304177/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6899272901/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (2178793827/10000000000) (317480491/1250000000) hM hS14 (by norm_num)
  have e2 := imul_nn (38035467199/10000000000) (38970111777/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-1700683607/500000000) (-8312346147/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (3100294443/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8260571117/10000000000) := iadd (3100294443/5000000000) (8260571117/10000000000) (iadd (20107130513/5000000000) (8301991141/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1224204773/2000000000) (-5317734087/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-8085085431/5000000000) (-973998509/625000000) hM hI14 (by norm_num)
  have f3 := icmul (2693308989/5000000000) (740146519/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3541780127/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5465818797/10000000000) := isub (3541780127/10000000000) (5465818797/10000000000) (isub (9462952279/10000000000) (434097471/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3100294443/5000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3541780127/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (17/32) (69/128) (723/640) (2064475/8388608) (3100294443/5000000000) (3541780127/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4862059523/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4904396841/10000000000) := imul_nn (4862059523/10000000000) (4904396841/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1213735267/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4897262997/10000000000) := imul_nn (1213735267/2500000000) (4897262997/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14862059523/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14904396841/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1213735267/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4897262997/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (881884983/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1806306887/10000000000) := imul_nn (881884983/5000000000) (1806306887/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5233019517/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5287421081/10000000000) := imul_nn (5233019517/10000000000) (5287421081/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16625829489/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1044418983/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2017592117/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5092342039/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-430063/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (11292979/5000000000) := imul_px (-430063/500000000) (11292979/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (947277139/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4788035537/10000000000) := imul_nn (947277139/2000000000) (4788035537/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16617228229/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8366644843/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (370608657/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2994543923/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt42.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-536190601/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1027005161/10000000000) := imul_px (-536190601/5000000000) (-1027005161/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (203196293/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (824736289/2000000000) := imul_nn (203196293/500000000) (824736289/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (15544847027/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (628251381/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (944413607/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (954820053/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt43.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1719720737/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-41676529/250000000) := imul_px (-1719720737/10000000000) (-41676529/250000000) hp6 hc6 (by norm_num)
  have hi6 : (851976689/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1735164661/5000000000) := imul_nn (851976689/2500000000) (1735164661/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1382512629/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2807844673/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1393511181/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11283365191/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt44.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2114320249/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2055507847/10000000000) := imul_px (-2114320249/10000000000) (-2055507847/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (563367767/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2880005139/10000000000) := imul_nn (563367767/2000000000) (2880005139/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11710806041/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5991857759/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25113017731/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25446735521/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt45.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1174521951/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-572147277/2500000000) := imul_px (-1174521951/5000000000) (-572147277/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1149368361/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1179628779/5000000000) := imul_nn (1149368361/5000000000) (1179628779/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (9361762139/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (969512641/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27411754453/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27805993079/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt46.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt46.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt46.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt46.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-619805267/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2417730927/10000000000) := imul_px (-619805267/2500000000) (-2417730927/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (184921203/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (381360681/2000000000) := imul_nn (184921203/1000000000) (381360681/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (6882541071/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7277395483/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29260966483/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7428199121/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt47.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt47.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt47.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt47.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-507929057/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2477965869/10000000000) := imul_px (-507929057/2000000000) (-2477965869/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (365029709/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1514746467/10000000000) := imul_nn (365029709/2500000000) (1514746467/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2171447893/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2399714807/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30721085319/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31227542951/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt48.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt48.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt48.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt48.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2552660461/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-7787943/31250000) := imul_px (-2552660461/10000000000) (-7787943/31250000) hp11 hc11 (by norm_num)
  have hi11 : (1123221507/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (117379837/1000000000) := imul_nn (1123221507/10000000000) (117379837/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (71609413/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1153643927/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15922153413/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32401341321/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt49.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt49.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt49.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt49.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2533174099/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-309321487/1250000000) := imul_px (-2533174099/10000000000) (-309321487/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (830974947/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (109593469/1250000000) := imul_nn (830974947/10000000000) (109593469/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-371469387/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-83642021/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32675281773/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33278089073/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (379793/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (381423/131072) := imul_nn (379793/131072) (381423/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5947/2048) (815/131072) (by norm_num) hx13
  have hc13 : (-9733269617/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4851894497/5000000000) := cos_encl2 _ (5947/2048) (isub (-9733269617/10000000000) (-4851894497/5000000000) (imul_py (-2429655811/2500000000) (-9718435367/10000000000) pt50.1 hd13.1 (by norm_num)) (imul_px (-14646373/10000000000) (14646373/10000000000) pt50.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (286877583/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (483185231/2000000000) := sin_encl2 _ (5947/2048) (iadd (286877583/1250000000) (483185231/2000000000) (imul_nn (2355450641/10000000000) (1177748089/5000000000) pt50.2 hd13.1 (by norm_num)) (imul_nx (-60429977/10000000000) (60429977/10000000000) pt50.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1245795189/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2434759033/10000000000) := imul_px (-1245795189/5000000000) (-2434759033/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (28791961/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (618445661/10000000000) := imul_nn (28791961/500000000) (618445661/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-25269759/78125000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-104081723/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33251120993/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16948267367/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1562865/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1569551/524288) := imul_nn (1562865/524288) (1569551/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3059/1024) (3343/524288) (by norm_num) hx14
  have hc14 : (-989101087/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9871212343/10000000000) := cos_encl2 _ (3059/1024) (isub (-989101087/1000000000) (-9871212343/10000000000) (imul_py (-4940606021/5000000000) (-9881011171/10000000000) pt51.1 hd14.1 (by norm_num)) (imul_px (-2449707/2500000000) (2449707/2500000000) pt51.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1473729143/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (399942717/2500000000) := sin_encl2 _ (3059/1024) (iadd (1473729143/10000000000) (399942717/2500000000) (imul_nn (307346877/2000000000) (768382813/5000000000) pt51.2 hd14.1 (by norm_num)) (imul_nx (-31502621/5000000000) (31502621/5000000000) pt51.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-486844651/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-37183961/156250000) := imul_px (-486844651/2000000000) (-37183961/156250000) hp14 hc14 (by norm_num)
  have hi14 : (355289851/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (393710967/10000000000) := imul_nn (355289851/10000000000) (393710967/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5668752407/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4981816579/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8401602711/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34290245701/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp53 rp54 h1 h2
  have hx15 : (200469/65536) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (201323/65536) := imul_nn (200469/65536) (201323/65536) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3139/1024) (427/65536) (by norm_num) hx15
  have hc15 : (-2493991909/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9965840781/10000000000) := cos_encl2 _ (3139/1024) (isub (-2493991909/2500000000) (-9965840781/10000000000) (imul_py (-9971010031/10000000000) (-4985399193/5000000000) pt52.1 hd15.1 (by norm_num)) (imul_px (-991521/2000000000) (991521/2000000000) pt52.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (347955617/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (412929839/5000000000) := sin_encl2 _ (3139/1024) (iadd (347955617/5000000000) (412929839/5000000000) (imul_nn (38043869/500000000) (190223383/2500000000) pt52.2 hd15.1 (by norm_num)) (imul_nx (-32483073/5000000000) (32483073/5000000000) pt52.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2366774243/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2314872189/10000000000) := imul_px (-2366774243/10000000000) (-2314872189/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (20205841/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (6122913/312500000) := imul_nn (20205841/1250000000) (6122913/312500000) hp15 hs15 (by norm_num)
  have hS15 : (-160710533/200000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-57005381/78125000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8442014393/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34486178917/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (3363317479/10000000000) (1883326559/5000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (19073676269/5000000000) (39120259209/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-7100322729/2000000000) (-6944616567/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1502264093/2500000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (2040957373/2500000000) := iadd (1502264093/2500000000) (2040957373/2500000000) (iadd (41510670017/10000000000) (42886912327/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-142426571/156250000) (-2060744523/2500000000) hT hS15 (by norm_num)
  have f2 := imul_py (-1010337273/625000000) (-15564964037/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (60617523/250000000) (18368739/62500000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3510665253/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1374429339/2500000000) := isub (3510665253/10000000000) (1374429339/2500000000) (isub (6449663493/10000000000) (1980604569/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1502264093/2500000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3510665253/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (17/32) (69/128) (363/320) (1990177/8388608) (1502264093/2500000000) (3510665253/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (9/8) ≤ t) (h4 : t ≤ (723/640)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (723/640) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (817323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (821077/1048576) := imul_nn (817323/1048576) (821077/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (25/32) (1877/1048576) (by norm_num) hx2
  have hc2 : (7087722531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1778235941/2500000000) := cos_encl2 _ (25/32) (isub (7087722531/10000000000) (1778235941/2500000000) (imul_nn (7100327459/10000000000) (1775084709/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24619/19531250) (24619/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7028953893/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3527192527/5000000000) := sin_encl2 _ (25/32) (iadd (7028953893/10000000000) (3527192527/5000000000) (imul_nn (880207979/1250000000) (1408335023/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12709939/10000000000) (12709939/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (606444191/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2447628381/5000000000) := imul_nn (606444191/1250000000) (2447628381/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4811326333/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4854955597/10000000000) := imul_nn (4811326333/10000000000) (4854955597/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1856444191/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7447628381/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4811326333/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4854955597/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3 : (10121/8192) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10167/8192) := imul_nn (10121/8192) (10167/8192) hT hL3 (by norm_num)
  have hd3 := dtrig _ (317/256) (23/8192) (by norm_num) hx3
  have hc3 : (3237662553/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (205671999/625000000) := cos_encl2 _ (317/256) (isub (3237662553/10000000000) (205671999/625000000) (imul_nn (652840167/2000000000) (1632106851/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13269141/5000000000) (13269141/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9443041673/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892281651/2000000000) := sin_encl2 _ (317/256) (iadd (9443041673/10000000000) (1892281651/2000000000) (imul_nn (36922681/39062500) (1181530449/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9164663/10000000000) (9164663/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (443859787/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (113756727/625000000) := imul_nn (443859787/2500000000) (113756727/625000000) hp3 hc3 (by norm_num)
  have hi3 : (1294571747/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1046616789/2000000000) := imul_nn (1294571747/2500000000) (1046616789/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (4156748169/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8357682197/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9989613321/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5044019771/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1642485/1048576) := imul_nn (1635339/1048576) (1642485/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3201/2048) (3573/1048576) (by norm_num) hx4
  have hc4 : (44005463/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1752397/156250000) := cos_encl2 _ (3201/2048) (isub (44005463/10000000000) (1752397/156250000) (imul_nn (9759901/1250000000) (78079663/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6814749/2000000000) (6814749/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1999874213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999961229/10000000000) := sin_encl2 _ (3201/2048) (iadd (1999874213/2000000000) (9999961229/10000000000) (imul_nn (15624433/15625000) (4999847587/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-53211/2000000000) (53211/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (5154599/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (10624161/2000000000) := imul_nn (5154599/2500000000) (10624161/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4685122731/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4736423011/10000000000) := imul_nn (4685122731/10000000000) (4736423011/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (260118923/156250000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16768485199/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3668684013/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14824462553/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (953307/524288) := imul_nn (949285/524288) (953307/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (929/512) (2011/524288) (by norm_num) hx5
  have hc5 : (-2449753971/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-593822151/2500000000) := cos_encl2 _ (929/512) (isub (-2449753971/10000000000) (-593822151/2500000000) (imul_py (-1206265081/5000000000) (-2412512413/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37223809/10000000000) (37223809/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4847648719/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9713876209/10000000000) := sin_encl2 _ (929/512) (iadd (4847648719/5000000000) (9713876209/10000000000) (imul_nn (1213068891/1250000000) (9704622519/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-925369/1000000000) (925369/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1028807493/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-61566861/625000000) := imul_px (-1028807493/10000000000) (-61566861/625000000) hp5 hc5 (by norm_num)
  have hi5 : (402079329/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2039737203/5000000000) := imul_nn (402079329/1000000000) (2039737203/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15618803579/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15783415423/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9347764671/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18903936959/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2122643/1048576) := imul_nn (2113645/1048576) (2122643/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4137/2048) (4499/1048576) (by norm_num) hx6
  have hc6 : (-4381308293/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4303970527/10000000000) := cos_encl2 _ (4137/2048) (isub (-4381308293/10000000000) (-4303970527/10000000000) (imul_py (-4342659397/10000000000) (-4342619423/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-603889/156250000) (603889/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4494565827/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9026479631/10000000000) := sin_encl2 _ (4137/2048) (iadd (4494565827/5000000000) (9026479631/10000000000) (imul_nn (1801552837/2000000000) (90078471/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-18632531/10000000000) (18632531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-208469161/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1615539711/10000000000) := imul_px (-208469161/1250000000) (-1615539711/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (843540811/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3435946543/10000000000) := imul_nn (843540811/2500000000) (3435946543/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13951050291/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (110686529/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11034846293/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11169941751/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2305343/1048576) := imul_nn (2295489/1048576) (2305343/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4493/2048) (4927/1048576) (by norm_num) hx7
  have hc7 : (-5873317289/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1449233889/2500000000) := cos_encl2 _ (4493/2048) (isub (-5873317289/10000000000) (-1449233889/2500000000) (imul_py (-5835158631/10000000000) (-2917547107/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-19079329/5000000000) (19079329/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4046754893/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8148435381/10000000000) := sin_encl2 _ (4493/2048) (iadd (4046754893/5000000000) (8148435381/10000000000) (imul_nn (4060463879/5000000000) (8121017409/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6854493/2500000000) (6854493/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1028709989/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-500006119/2500000000) := imul_px (-1028709989/5000000000) (-500006119/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (698093739/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1427196329/5000000000) := imul_nn (698093739/2500000000) (1427196329/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11893630313/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3041962809/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12431033771/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (78732113/31250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (1226497/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1231615/524288) := imul_nn (1226497/524288) (1231615/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4801/2048) (2559/524288) (by norm_num) hx8
  have hc8 : (-7020944643/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951014663/10000000000) := cos_encl2 _ (4801/2048) (isub (-7020944643/10000000000) (-6951014663/10000000000) (imul_py (-6986021261/10000000000) (-1397187609/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17461691/5000000000) (17461691/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3560460111/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1797300417/2500000000) := sin_encl2 _ (4801/2048) (iadd (3560460111/5000000000) (1797300417/2500000000) (imul_nn (715501833/1000000000) (178877589/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8524527/2500000000) (8524527/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-286077579/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-139331931/625000000) := imul_px (-286077579/1250000000) (-139331931/625000000) hp8 hc8 (by norm_num)
  have hi8 : (1141901277/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1171733727/5000000000) := imul_nn (1141901277/5000000000) (1171733727/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (9605009681/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (496927017/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1696616881/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13768871807/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2602801/1048576) := imul_nn (2591951/1048576) (2602801/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5073/2048) (5425/1048576) (by norm_num) hx9
  have hc9 : (-3951949987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3919991279/5000000000) := cos_encl2 _ (5073/2048) (isub (-3951949987/5000000000) (-3919991279/5000000000) (imul_py (-983999243/1250000000) (-1967972147/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3190603/1000000000) (3190603/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6126175857/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7759641/12500000) := sin_encl2 _ (5073/2048) (iadd (6126175857/10000000000) (7759641/12500000) (imul_nn (308345153/500000000) (6166985597/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40727203/10000000000) (40727203/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2417938977/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1178782067/5000000000) := imul_px (-2417938977/10000000000) (-1178782067/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (184220467/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (94952307/500000000) := imul_nn (184220467/1000000000) (94952307/500000000) hp9 hs9 (by norm_num)
  have hS9 : (449191919/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3790488103/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14494037383/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14718394877/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10 : (1358013/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1363779/524288) := imul_nn (1358013/524288) (1363779/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1329/512) (2883/524288) (by norm_num) hx10
  have hc10 : (-4287603543/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1703595959/2000000000) := cos_encl2 _ (1329/512) (isub (-4287603543/5000000000) (-1703595959/2000000000) (imul_py (-8546658049/10000000000) (-133539513/156250000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28549037/10000000000) (28549037/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (257235493/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047756511/2000000000) := sin_encl2 _ (1329/512) (iadd (257235493/500000000) (1047756511/2000000000) (imul_nn (64896337/125000000) (1038357091/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-469971/100000000) (469971/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-19362989/78125000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-302253527/1250000000) := imul_px (-19362989/78125000) (-302253527/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1460446479/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1514147293/10000000000) := imul_nn (1460446479/10000000000) (1514147293/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (294288007/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (516294799/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6089704249/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30950937047/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11 : (2828405/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2840459/1048576) := imul_nn (2828405/1048576) (2840459/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (173/64) (6027/1048576) (by norm_num) hx11
  have hc11 : (-1134804411/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9029480903/10000000000) := cos_encl2 _ (173/64) (isub (-1134804411/1250000000) (-9029480903/10000000000) (imul_py (-2263508219/2500000000) (-1810776663/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6100603/2500000000) (6100603/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1048353717/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1074391613/2500000000) := sin_encl2 _ (173/64) (iadd (1048353717/2500000000) (1074391613/2500000000) (imul_nn (2122727797/5000000000) (2122762863/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26020363/5000000000) (26020363/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-311562739/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2433049143/10000000000) := imul_px (-311562739/1250000000) (-2433049143/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1129941417/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (294976289/2500000000) := imul_nn (1129941417/10000000000) (294976289/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (11080531/50000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2729898847/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15789231331/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32130842203/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-5033251/40000000) (-1004173121/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (17762885247/5000000000) (18148905401/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-3427190129/1250000000) (-26763540573/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (856242089/1250000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (2132524277/2500000000) := iadd (856242089/1250000000) (2132524277/2500000000) (iadd (2141716109/625000000) (35293637681/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (99724779/400000000) (770983151/2500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-7405155039/5000000000) (-14308990893/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (12429355587/10000000000) (3244739179/2500000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (955788413/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (1092977419/2000000000) := isub (955788413/2500000000) (1092977419/2000000000) (isub (525065949/312500000) (8947121341/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (856242089/1250000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (955788413/2500000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (69/128) (35/64) (723/640) (4606217/16777216) (856242089/1250000000) (955788413/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (723/640) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (723/640) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (205269/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206123/262144) := imul_nn (205269/262144) (206123/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1607/2048) (427/262144) (by norm_num) hx2
  have hc2 : (1766177579/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7087738661/10000000000) := cos_encl2 _ (1607/2048) (isub (1766177579/2500000000) (7087738661/10000000000) (imul_nn (3538109897/5000000000) (7076229183/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-5754739/5000000000) (5754739/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7054366999/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (707742897/1000000000) := sin_encl2 _ (1607/2048) (iadd (7054366999/10000000000) (707742897/1000000000) (imul_nn (7065893297/10000000000) (441618917/625000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-5763149/5000000000) (5763149/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2417900821/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2438955077/5000000000) := imul_nn (2417900821/5000000000) (2438955077/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4828721631/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2435407419/5000000000) := imul_nn (4828721631/10000000000) (2435407419/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7417900821/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7438955077/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4828721631/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2435407419/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3 : (162669/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163347/131072) := imul_nn (162669/131072) (163347/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2547/2048) (339/131072) (by norm_num) hx3
  have hc3 : (637779057/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1618944959/5000000000) := cos_encl2 _ (2547/2048) (isub (637779057/2000000000) (1618944959/5000000000) (imul_nn (3213387227/10000000000) (401674747/1250000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-12245971/5000000000) (12245971/5000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (946129687/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1184743823/1250000000) := sin_encl2 _ (2547/2048) (iadd (946129687/1000000000) (1184743823/1250000000) (imul_nn (946960789/1000000000) (2367409891/2500000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-415551/500000000) (415551/500000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (174869661/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1790869741/10000000000) := imul_nn (174869661/1000000000) (1790869741/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2594148801/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (524223347/1000000000) := imul_nn (2594148801/5000000000) (524223347/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (4146124563/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3333755979/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10017019233/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2528262077/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4 : (1642153/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1648983/1048576) := imul_nn (1642153/1048576) (1648983/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1607/1024) (3415/1048576) (by norm_num) hx4
  have hc4 : (-3592827/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5896479/1250000000) := cos_encl2 _ (1607/1024) (isub (-3592827/2000000000) (5896479/1250000000) (imul_nn (14603809/10000000000) (912743/625000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-4070993/1250000000) (4070993/1250000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499994437/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000036899/10000000000) := sin_encl2 _ (1607/1024) (iadd (499994437/500000000) (10000036899/10000000000) (imul_nn (4999968151/5000000000) (9999989337/10000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-23781/5000000000) (23781/5000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-132947/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (11171331/5000000000) := imul_px (-132947/156250000) (11171331/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4685365283/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4736458851/10000000000) := imul_nn (4685365283/10000000000) (4736458851/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4143997411/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16691122557/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3675596129/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14849507159/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5 : (238269/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239299/131072) := imul_nn (238269/131072) (239299/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3731/2048) (515/131072) (by norm_num) hx5
  have hc5 : (-50432079/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-244546407/1000000000) := cos_encl2 _ (3731/2048) (isub (-50432079/200000000) (-244546407/1000000000) (imul_py (-620885899/2500000000) (-310440553/1250000000) pt42.1 hd5.1 (by norm_num)) (imul_px (-19030177/5000000000) (19030177/5000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9676859521/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9696450667/10000000000) := sin_encl2 _ (3731/2048) (iadd (9676859521/10000000000) (9696450667/10000000000) (imul_nn (9686617707/10000000000) (9686692481/10000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-4879093/5000000000) (4879093/5000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1058981869/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-253543163/2500000000) := imul_px (-1058981869/10000000000) (-253543163/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2006573397/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4072156313/10000000000) := imul_nn (2006573397/5000000000) (4072156313/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (620680311/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3135389981/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1871553131/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1182603967/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6 : (530609/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (530609/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2077/1024) (1103/262144) (by norm_num) hx6
  have hc6 : (-1113757409/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4379493453/10000000000) := cos_encl2 _ (2077/1024) (isub (-1113757409/2500000000) (-4379493453/10000000000) (imul_py (-552160137/1250000000) (-4417241993/10000000000) pt43.1 hd6.1 (by norm_num)) (imul_px (-1887427/500000000) (1887427/500000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4476412049/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8990075917/10000000000) := sin_encl2 _ (2077/1024) (iadd (4476412049/5000000000) (8990075917/10000000000) (imul_nn (8971410299/10000000000) (2242872429/2500000000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-18586201/10000000000) (18586201/10000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1695815457/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-82194401/500000000) := imul_px (-1695815457/10000000000) (-82194401/500000000) hp6 hc6 (by norm_num)
  have hi6 : (3360534829/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3422089401/10000000000) := imul_nn (3360534829/10000000000) (3422089401/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6910596159/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2806612377/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22076066139/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22343752873/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7 : (2304645/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2304645/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4511/2048) (4987/1048576) (by norm_num) hx7
  have hc7 : (-1486171603/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2933931861/5000000000) := cos_encl2 _ (4511/2048) (isub (-1486171603/2500000000) (-2933931861/5000000000) (imul_py (-5906308467/10000000000) (-5906241667/10000000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-7675589/2000000000) (7675589/2000000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (201030933/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4048754541/5000000000) := sin_encl2 _ (4511/2048) (iadd (201030933/250000000) (4048754541/5000000000) (imul_nn (8069327569/10000000000) (8069418833/10000000000) pt44.2 hd7.1 (by norm_num)) (imul_nx (-28090249/10000000000) (28090249/10000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-416484109/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2024495693/10000000000) := imul_px (-416484109/2000000000) (-2024495693/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2774340219/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1418276601/5000000000) := imul_nn (2774340219/10000000000) (1418276601/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11738771773/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (750535387/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12425203179/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1007212243/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (2463229/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473475/1048576) := imul_nn (2463229/1048576) (2473475/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4821/2048) (5123/1048576) (by norm_num) hx8
  have hc8 : (-1418036723/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3510427179/5000000000) := cos_encl2 _ (4821/2048) (isub (-1418036723/2000000000) (-3510427179/5000000000) (imul_py (-7055561091/10000000000) (-3527738441/5000000000) pt45.1 hd8.1 (by norm_num)) (imul_px (-8655631/2500000000) (8655631/2500000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3525992427/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7121011771/10000000000) := sin_encl2 _ (4821/2048) (iadd (3525992427/5000000000) (7121011771/10000000000) (imul_nn (7086456023/10000000000) (3543270301/5000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-34471169/10000000000) (34471169/10000000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-577797623/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2251709697/10000000000) := imul_px (-577797623/2500000000) (-2251709697/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2261693787/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2321239561/10000000000) := imul_nn (2261693787/10000000000) (2321239561/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9427581281/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1951371299/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5422420029/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6875386409/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (162669/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (162669/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2547/1024) (339/65536) (by norm_num) hx9
  have hc9 : (-3983147817/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-790322759/1000000000) := cos_encl2 _ (2547/1024) (isub (-3983147817/5000000000) (-790322759/1000000000) (imul_py (-7934814691/10000000000) (-7934708533/10000000000) pt46.1 hd9.1 (by norm_num)) (imul_px (-31480943/10000000000) (31480943/10000000000) pt46.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6044818047/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (612698877/1000000000) := sin_encl2 _ (2547/1024) (iadd (6044818047/10000000000) (612698877/1000000000) (imul_nn (6085862697/10000000000) (152148603/250000000) pt46.2 hd9.1 (by norm_num)) (imul_nx (-820893/200000000) (820893/200000000) pt46.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2437026883/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-594145643/2500000000) := imul_px (-2437026883/10000000000) (-594145643/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (454434883/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (187435127/1000000000) := imul_nn (454434883/2500000000) (187435127/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (3495277199/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7380273923/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28929839677/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14687948453/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10 : (681809/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (681809/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2669/1024) (1455/262144) (by norm_num) hx10
  have hc10 : (-8630240169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8573497321/10000000000) := cos_encl2 _ (2669/1024) (isub (-8630240169/10000000000) (-8573497321/10000000000) (imul_py (-1720386999/2000000000) (-1720360499/2000000000) pt47.1 hd10.1 (by norm_num)) (imul_px (-14152587/5000000000) (14152587/5000000000) pt47.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1262963817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1286855479/2500000000) := sin_encl2 _ (2669/1024) (iadd (1262963817/2500000000) (1286855479/2500000000) (imul_nn (1019919863/2000000000) (5099677869/10000000000) pt47.2 hd10.1 (by norm_num)) (imul_nx (-47744047/10000000000) (47744047/10000000000) pt47.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-498873723/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2433788167/10000000000) := imul_px (-498873723/2000000000) (-2433788167/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1434087527/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (743870821/5000000000) := imul_nn (1434087527/10000000000) (743870821/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (4496185783/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1236621439/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7590981801/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7715909637/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11 : (2840171/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2852245/1048576) := imul_nn (2840171/1048576) (2852245/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5559/2048) (6037/1048576) (by norm_num) hx11
  have hc11 : (-9124996121/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4538566681/5000000000) := cos_encl2 _ (5559/2048) (isub (-9124996121/10000000000) (-4538566681/5000000000) (imul_py (-9101140161/10000000000) (-4550494661/5000000000) pt48.1 hd11.1 (by norm_num)) (imul_px (-596399/250000000) (596399/250000000) pt48.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4091112143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048994347/2500000000) := sin_encl2 _ (5559/2048) (iadd (4091112143/10000000000) (1048994347/2500000000) (imul_nn (1035877607/2500000000) (4143579103/10000000000) pt48.2 hd11.1 (by norm_num)) (imul_nx (-10479657/2000000000) (10479657/2000000000) pt48.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2505285279/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2445889391/10000000000) := imul_px (-2505285279/10000000000) (-2445889391/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1102375319/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (576006841/5000000000) := imul_nn (1102375319/10000000000) (576006841/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (248862563/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (500119273/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31466302523/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3201565223/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp75 rp76 h1 h2
  have hx12 : (2943521/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2943521/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5761/2048) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4741872303/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9445967967/10000000000) := cos_encl2 _ (5761/2048) (isub (-4741872303/5000000000) (-9445967967/10000000000) (imul_py (-1892987331/2000000000) (-4732387959/5000000000) pt49.1 hd12.1 (by norm_num)) (imul_px (-18807951/10000000000) (18807951/10000000000) pt49.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172008357/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (820596161/2500000000) := sin_encl2 _ (5761/2048) (iadd (3172008357/10000000000) (820596161/2500000000) (imul_nn (3227169097/10000000000) (100850747/312500000) pt49.2 hd12.1 (by norm_num)) (imul_nx (-2758037/500000000) (2758037/500000000) pt49.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-621117779/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2426995279/10000000000) := imul_px (-621117779/2500000000) (-2426995279/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (101874807/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (859891339/10000000000) := imul_nn (101874807/1250000000) (859891339/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-123392653/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (36800543/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32281300979/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32875543569/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (-33925501/10000000000) (56876301/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (36467782199/10000000000) (37293194737/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1863353337/625000000) (-7280985837/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (3310101653/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8396756593/10000000000) := iadd (3310101653/5000000000) (8396756593/10000000000) (iadd (18216928349/5000000000) (37520699941/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-559894163/10000000000) (2609101/312500000) hT hS12 (by norm_num)
  have f2 := imul_py (-947098179/625000000) (-7313732253/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (305624421/312500000) (2579674017/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (149954971/400000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (341067539/625000000) := isub (149954971/400000000) (341067539/625000000) (isub (14067570343/10000000000) (952316381/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3310101653/5000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (149954971/400000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (69/128) (35/64) (363/320) (4395153/16777216) (3310101653/5000000000) (149954971/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt77.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt77.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4844557827/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1222128047/2500000000) := imul_nn (4844557827/10000000000) (1222128047/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2435382267/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2457383343/5000000000) := imul_nn (2435382267/5000000000) (2457383343/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14844557827/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3722128047/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2435382267/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2457383343/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt78.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1734541463/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1778986397/10000000000) := imul_nn (1734541463/10000000000) (1778986397/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5242211431/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1324312871/2500000000) := imul_nn (5242211431/10000000000) (1324312871/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (1657909929/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3333499717/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2022595193/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1021201817/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt79.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt79.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt79.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt79.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-39646609/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-884581/1250000000) := imul_px (-39646609/10000000000) (-884581/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (947255203/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4788040089/10000000000) := imul_nn (947255203/2000000000) (4788040089/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16539452681/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16660421937/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (742462599/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15000058259/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt80.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-220863059/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1058969107/10000000000) := imul_px (-220863059/2000000000) (-1058969107/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (202778879/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (514422729/1250000000) := imul_nn (202778879/500000000) (514422729/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (7717568693/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1560145283/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (472620739/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19115440091/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt81.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt81.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-874343637/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-42376859/250000000) := imul_px (-874343637/5000000000) (-42376859/250000000) hp6 hc6 (by norm_num)
  have hi6 : (1696771843/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (864086781/2500000000) := imul_nn (1696771843/5000000000) (864086781/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (213850783/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1390637847/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11149186623/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4514357443/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2140316493/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2082174989/10000000000) := imul_px (-2140316493/10000000000) (-2082174989/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2797728529/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2860186769/10000000000) := imul_nn (2797728529/10000000000) (2860186769/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11546133619/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11824203481/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1003844071/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (794749187/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt83.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt83.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt83.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt83.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1185895111/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-144444127/625000000) := imul_px (-1185895111/5000000000) (-144444127/625000000) hp8 hc8 (by norm_num)
  have hi8 : (455203051/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2336472347/10000000000) := imul_nn (455203051/2000000000) (2336472347/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9174343397/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9513097449/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2737211703/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27768446331/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt84.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt84.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt84.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt84.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-3997543/16000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-487347947/2000000000) := imul_px (-3997543/16000000) (-487347947/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (912008243/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1881594377/10000000000) := imul_nn (912008243/5000000000) (1881594377/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3337939511/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3538178857/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7299033379/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7412510177/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt85.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt85.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt85.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt85.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1277771381/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2493730079/10000000000) := imul_px (-1277771381/5000000000) (-2493730079/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (716556853/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1487685951/10000000000) := imul_nn (716556853/5000000000) (1487685951/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (206016813/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (916525527/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15314623611/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31137726659/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt86.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-256536307/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-7827847/31250000) := imul_px (-256536307/1000000000) (-7827847/31250000) hp11 hc11 (by norm_num)
  have hi11 : (1094992223/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1145231673/10000000000) := imul_nn (1094992223/10000000000) (1145231673/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (155497319/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (415543319/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6344847889/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8070739583/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt87.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt87.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt87.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt87.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2542982181/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-621106333/2500000000) := imul_px (-2542982181/10000000000) (-621106333/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (32065793/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (52955157/625000000) := imul_nn (32065793/400000000) (52955157/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-988008991/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-406708737/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3252588427/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8282560211/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (381343/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (382945/131072) := imul_nn (381343/131072) (382945/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5971/2048) (801/131072) (by norm_num) hx13
  have hc13 : (-4879628287/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9731678977/10000000000) := cos_encl2 _ (5971/2048) (isub (-4879628287/5000000000) (-9731678977/10000000000) (imul_py (-4872779383/5000000000) (-1949075357/2000000000) pt88.1 hd13.1 (by norm_num)) (imul_px (-856113/625000000) (856113/625000000) pt88.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (272731069/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1150501727/5000000000) := sin_encl2 _ (5971/2048) (iadd (272731069/1250000000) (1150501727/5000000000) (imul_nn (89656203/400000000) (2241446931/10000000000) pt88.2 hd13.1 (by norm_num)) (imul_nx (-59556523/10000000000) (59556523/10000000000) pt88.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2498242701/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-488351371/2000000000) := imul_px (-2498242701/10000000000) (-488351371/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (547443423/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (117805389/2000000000) := imul_nn (547443423/10000000000) (117805389/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-871562923/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-356058199/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33073327693/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33719267789/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3139101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3152355/1048576) := imul_nn (3139101/1048576) (3152355/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3) (6627/1048576) (by norm_num) hx14
  have hc14 : (-1238605469/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9890808467/10000000000) := cos_encl2 _ (3) (isub (-1238605469/1250000000) (-9890808467/10000000000) (imul_py (-9899924967/10000000000) (-2474931813/2500000000) pt89.1 hd14.1 (by norm_num)) (imul_px (-1783757/2000000000) (1783757/2000000000) pt89.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1348604373/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (368441901/2500000000) := sin_encl2 _ (3) (iadd (1348604373/10000000000) (368441901/2500000000) (imul_nn (176396487/1250000000) (1411200081/10000000000) pt89.2 hd14.1 (by norm_num)) (imul_nx (-62567523/10000000000) (62567523/10000000000) pt89.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2438612009/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-119224889/500000000) := imul_px (-2438612009/10000000000) (-119224889/500000000) hp14 hc14 (by norm_num)
  have hi14 : (325124497/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (45337623/1250000000) := imul_nn (325124497/10000000000) (45337623/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-5924863701/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1308240843/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3339845219/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34081968773/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp53 rp54 h1 h2
  have hx15 : (1610409/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1617239/524288) := imul_nn (1610409/524288) (1617239/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (197/64) (3415/524288) (by norm_num) hx15
  have hc15 : (-9983997297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2493880771/2500000000) := cos_encl2 _ (197/64) (isub (-9983997297/10000000000) (-2493880771/2500000000) (imul_py (-1995973209/2000000000) (-155932099/156250000) pt90.1 hd15.1 (by norm_num)) (imul_px (-1032813/2500000000) (1032813/2500000000) pt90.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (28461613/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (34962767/500000000) := sin_encl2 _ (197/64) (iadd (28461613/500000000) (34962767/500000000) (imul_nn (39639817/625000000) (19820329/312500000) pt90.2 hd15.1 (by norm_num)) (imul_nx (-16251203/2500000000) (16251203/2500000000) pt90.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-118433963/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2317121201/10000000000) := imul_px (-118433963/500000000) (-2317121201/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (132221651/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (82948321/5000000000) := imul_nn (132221651/10000000000) (82948321/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8293542961/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7550084573/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (33530673841/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6849573083/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (3480117107/10000000000) (3887598263/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (19018179069/5000000000) (24381537/6250000) hT hI15 (by norm_num)
  have e3 := icmul (-355301889/100000000) (-6951363603/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1197257269/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (1017654931/1250000000) := iadd (1197257269/2000000000) (1017654931/1250000000) (iadd (8303295049/2000000000) (42898057463/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-472343189/500000000) (-8564627187/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-8026843457/5000000000) (-15455544973/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (396664953/2000000000) (248844963/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3520231563/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (2752867481/5000000000) := isub (3520231563/10000000000) (2752867481/5000000000) (isub (6008681193/10000000000) (7489059727/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1197257269/2000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3520231563/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (17/32) (69/128) (729/640) (1990177/8388608) (1197257269/2000000000) (3520231563/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt91.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt91.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt91.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt91.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1207585587/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (974803441/2000000000) := imul_nn (1207585587/2500000000) (974803441/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (39080903/80000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2464445217/5000000000) := imul_nn (39080903/80000000) (2464445217/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3707585587/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2974803441/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (39080903/80000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2464445217/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt92.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt92.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt92.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt92.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (427421059/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (350466779/2000000000) := imul_nn (427421059/2500000000) (350466779/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2625513953/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5305463873/10000000000) := imul_nn (2625513953/5000000000) (5305463873/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2067503323/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (166263511/100000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10136140781/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10234354307/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt93.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt93.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-36308539/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-9803699/2500000000) := imul_px (-36308539/5000000000) (-9803699/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1183973407/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4787882151/10000000000) := imul_nn (1183973407/2500000000) (4787882151/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8233704753/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1036696019/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14872034409/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7511118229/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt94.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt94.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1134353697/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-272179283/2500000000) := imul_px (-1134353697/10000000000) (-272179283/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2023742479/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (821482799/2000000000) := imul_nn (2023742479/5000000000) (821482799/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (15333055809/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3874604793/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18919519367/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19129650453/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt95.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt95.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-88876361/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-6891907/40000000) := imul_px (-88876361/500000000) (-6891907/40000000) hp6 hc6 (by norm_num)
  have hi6 : (211183931/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1721065359/5000000000) := imul_nn (211183931/625000000) (1721065359/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (13555528589/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6887721211/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22298462263/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22571781171/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt96.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt96.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-541700363/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2107997853/10000000000) := imul_px (-541700363/2500000000) (-2107997853/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (86808839/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2840621241/10000000000) := imul_nn (86808839/312500000) (2840621241/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11388727137/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11667444569/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25076345111/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6353100603/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt97.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt97.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt97.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt97.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-598577379/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-233340337/1000000000) := imul_px (-598577379/2500000000) (-233340337/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (90123037/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2313465139/10000000000) := imul_nn (90123037/400000000) (2313465139/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8994417621/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9334041199/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6832355259/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27725867551/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt98.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt98.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt98.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt98.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2517444459/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-613873209/2500000000) := imul_px (-2517444459/10000000000) (-613873209/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1798625121/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (232023953/1250000000) := imul_nn (1798625121/10000000000) (232023953/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (3238486581/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6878548363/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29128046157/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1183282367/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt99.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-257181093/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-627484847/2500000000) := imul_px (-257181093/1000000000) (-627484847/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (351190359/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (182394243/1250000000) := imul_nn (351190359/2500000000) (182394243/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (488145279/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (174744359/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30532807593/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31041213119/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt100.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt100.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt100.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt100.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1288870791/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-629341233/2500000000) := imul_px (-1288870791/5000000000) (-629341233/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1066624603/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (558260389/5000000000) := imul_nn (1066624603/10000000000) (558260389/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (26548413/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1851244043/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7899858049/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32157733897/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt101.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt101.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt101.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt101.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1276221299/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-311741993/1250000000) := imul_px (-1276221299/5000000000) (-311741993/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (7721867/100000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (81771917/1000000000) := imul_nn (7721867/100000000) (81771917/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-306255487/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-642691901/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2023226181/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32975453067/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt102.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt102.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt102.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt102.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-250486669/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2448630073/10000000000) := imul_px (-250486669/1000000000) (-2448630073/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (51754799/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (558537511/10000000000) := imul_nn (51754799/1000000000) (558537511/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1864944319/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1545660987/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16444583443/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16766995289/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3152011/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3165045/1048576) := imul_nn (3152011/1048576) (3165045/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6169/2048) (6517/1048576) (by norm_num) hx14
  have hc14 : (-2481108133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4954101481/5000000000) := cos_encl2 _ (6169/2048) (isub (-2481108133/2500000000) (-4954101481/5000000000) (imul_py (-9916413509/10000000000) (-1983244397/2000000000) pt103.1 hd14.1 (by norm_num)) (imul_px (-8019023/10000000000) (8019023/10000000000) pt103.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1228592869/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (675940353/5000000000) := sin_encl2 _ (6169/2048) (iadd (1228592869/10000000000) (675940353/5000000000) (imul_nn (1290224327/10000000000) (40320289/312500000) pt103.2 hd14.1 (by norm_num)) (imul_nx (-30815729/5000000000) (30815729/5000000000) pt103.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-15265303/62500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2388691283/10000000000) := imul_px (-15265303/62500000) (-2388691283/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (296191861/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (166352029/5000000000) := imul_nn (296191861/10000000000) (166352029/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3086168559/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5480013257/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33185358747/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8466673659/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp53 rp54 h1 h2
  have hx15 : (3234131/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3247789/1048576) := imul_nn (3234131/1048576) (3247789/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3165/1024) (6829/1048576) (by norm_num) hx15
  have hc15 : (-9990418817/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4991798307/5000000000) := cos_encl2 _ (3165/1024) (isub (-9990418817/10000000000) (-4991798307/5000000000) (imul_py (-624194601/625000000) (-1997380363/2000000000) pt104.1 hd15.1 (by norm_num)) (imul_px (-3305201/10000000000) (3305201/10000000000) pt104.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (442452043/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (572547797/10000000000) := sin_encl2 _ (3165/1024) (iadd (442452043/10000000000) (572547797/10000000000) (imul_nn (253747269/5000000000) (253752651/5000000000) pt104.2 hd15.1 (by norm_num)) (imul_nx (-13008499/2000000000) (13008499/2000000000) pt104.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-9480811/40000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1159498263/5000000000) := imul_px (-9480811/40000000) (-1159498263/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (102773057/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (135835583/10000000000) := imul_nn (102773057/10000000000) (135835583/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2135634967/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7799009783/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8322032951/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34002530219/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp106 rp107 h1 h2
  have hx16 : (3311353/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3325191/1048576) := imul_nn (3311353/1048576) (3325191/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6481/2048) (6919/1048576) (by norm_num) hx16
  have hc16 : (-9998879491/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4997816171/5000000000) := cos_encl2 _ (6481/2048) (isub (-9998879491/10000000000) (-4997816171/5000000000) (imul_py (-4998682369/5000000000) (-1999429419/2000000000) pt105.1 hd16.1 (by norm_num)) (imul_nx (-1514753/10000000000) (1514753/10000000000) pt105.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-288602/9765625) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-163588773/10000000000) := sin_encl2 _ (6481/2048) (iadd (-288602/9765625) (-163588773/10000000000) (imul_py (-22956111/1000000000) (-229556111/10000000000) pt105.2 hd16.1 (by norm_num)) (imul_nx (-32983669/5000000000) (32983669/5000000000) pt105.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1146127293/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-448480977/2000000000) := imul_px (-1146127293/5000000000) (-448480977/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-16937559/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-7339851/2000000000) := imul_px (-16937559/2500000000) (-7339851/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5417397227/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2510353667/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (259534231/78125000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8491457741/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (4628464573/10000000000) (5078809901/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (37840090879/10000000000) (19424209583/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (-1146127293/312500000) (-448480977/125000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1448120519/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (8048750907/10000000000) := iadd (1448120519/2500000000) (8048750907/10000000000) (iadd (10617138863/2500000000) (43927229067/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12392296157/10000000000) (-2287559779/2000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-3184296653/2000000000) (-15312519629/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-16937559/156250000) (-7339851/125000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (109606611/312500000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (2783844073/5000000000) := isub (109606611/312500000) (2783844073/5000000000) (isub (182513967/625000000) (448368437/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1448120519/2500000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (109606611/312500000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (17/32) (69/128) (183/160) (961549/4194304) (1448120519/2500000000) (109606611/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt77.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt77.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (963678893/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (607763911/1250000000) := imul_nn (963678893/2000000000) (607763911/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4844459641/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1222055999/2500000000) := imul_nn (4844459641/10000000000) (1222055999/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2963678893/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1857763911/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4844459641/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1222055999/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt78.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (214964737/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1763782739/10000000000) := imul_nn (214964737/1250000000) (1763782739/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5197410961/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (262598993/500000000) := imul_nn (5197410961/10000000000) (262598993/500000000) hp3 hs3 (by norm_num)
  have hS3 : (16538112361/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16625894027/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5020935301/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (633762741/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt79.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt79.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt79.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt79.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-2451221/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3500209/5000000000) := imul_px (-2451221/625000000) (-3500209/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (292828549/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (947292671/2000000000) := imul_nn (292828549/625000000) (947292671/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (659955713/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16618893609/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7363563693/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14876667211/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt80.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1090516947/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1045737207/10000000000) := imul_px (-1090516947/10000000000) (-1045737207/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4004902827/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4063960403/10000000000) := imul_nn (4004902827/10000000000) (4063960403/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7704187939/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7786578201/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18732030213/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9470313807/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt81.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt81.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-86218967/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-83575591/500000000) := imul_px (-86218967/500000000) (-83575591/500000000) hp6 hc6 (by norm_num)
  have hi6 : (1673185707/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (681660313/2000000000) := imul_nn (1673185707/5000000000) (681660313/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (6841998269/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6950822291/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22078401627/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22348929179/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-527006143/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2050760499/10000000000) := imul_px (-527006143/2500000000) (-2050760499/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (688879559/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2817033839/10000000000) := imul_nn (688879559/2500000000) (2817033839/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5787985983/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11850884083/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24833919863/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12582981509/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt83.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt83.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt83.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt83.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2333570269/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-568465943/2500000000) := imul_px (-2333570269/10000000000) (-568465943/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (69979327/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (28735269/125000000) := imul_nn (69979327/312500000) (28735269/125000000) hp8 hs8 (by norm_num)
  have hS8 : (9242401697/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9577020311/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27073258327/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13732392269/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt84.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt84.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt84.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt84.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-491188537/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1197633931/5000000000) := imul_px (-491188537/2000000000) (-1197633931/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1792972801/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (924785639/5000000000) := imul_nn (1792972801/10000000000) (924785639/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1696614753/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7181752449/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3608278891/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3664294477/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt85.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt85.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt85.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt85.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-156873917/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-244927133/1000000000) := imul_px (-156873917/625000000) (-244927133/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (28151277/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (36529089/250000000) := imul_nn (28151277/200000000) (36529089/250000000) hp10 hs10 (by norm_num)
  have hS10 : (213823817/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4732481119/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15136897489/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1923469961/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt86.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1258876069/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2458421683/10000000000) := imul_px (-1258876069/5000000000) (-2458421683/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1074669951/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (561988579/5000000000) := imul_nn (1074669951/10000000000) (561988579/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (879362101/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (568514859/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31348464929/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15949748267/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp75 rp76 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt87.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt87.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt87.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt87.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2494090627/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2436659271/10000000000) := imul_px (-2494090627/10000000000) (-2436659271/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (9827903/125000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (830992599/10000000000) := imul_nn (9827903/125000000) (830992599/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-29414657/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-32519967/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32134697169/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32730489133/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (1473561/200000000) (169478981/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (36452797101/10000000000) (37282072779/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-7482271881/2500000000) (-7309977813/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6597387627/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8381119489/10000000000) := iadd (6597387627/10000000000) (8381119489/10000000000) (iadd (36526475151/10000000000) (37621030741/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-837628319/10000000000) (-184449187/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-3017341967/2000000000) (-7280517327/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (29483709/31250000) (2492977797/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3751495147/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (683434221/1250000000) := isub (3751495147/10000000000) (683434221/1250000000) (isub (2744681267/2000000000) (1862782581/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6597387627/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3751495147/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (69/128) (35/64) (729/640) (4395153/16777216) (6597387627/10000000000) (3751495147/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt91.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt91.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt91.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt91.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2402127879/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2423847293/5000000000) := imul_nn (2402127879/5000000000) (2423847293/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4858730493/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4902271467/10000000000) := imul_nn (4858730493/10000000000) (4902271467/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7402127879/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7423847293/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4858730493/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4902271467/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt92.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt92.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt92.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt92.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1695073101/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (347471603/2000000000) := imul_nn (1695073101/10000000000) (347471603/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (520615209/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (328757629/625000000) := imul_nn (520615209/1000000000) (328757629/625000000) hp3 hs3 (by norm_num)
  have hS3 : (16499328859/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16585052601/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10064882583/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10162393531/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt93.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt93.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-71834847/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-19396187/5000000000) := imul_px (-71834847/10000000000) (-19396187/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4684878517/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2368153559/5000000000) := imul_nn (4684878517/10000000000) (2368153559/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4106873503/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16546260227/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (147497611/100000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14898700649/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt94.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt94.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1120180021/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-134389191/1250000000) := imul_px (-1120180021/10000000000) (-134389191/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (3996911323/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4056092123/10000000000) := imul_nn (3996911323/10000000000) (4056092123/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15307313991/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15471146699/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18746672423/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4738698193/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt95.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt95.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1752818391/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-33980527/200000000) := imul_px (-1752818391/10000000000) (-33980527/200000000) hp6 hc6 (by norm_num)
  have hi6 : (208248349/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (424285347/1250000000) := imul_nn (208248349/625000000) (424285347/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (33886239/25000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13772120349/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22078646007/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5587268887/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt96.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt96.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-106705497/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-519048441/2500000000) := imul_px (-106705497/500000000) (-519048441/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1367985987/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (559552701/2000000000) := imul_nn (1367985987/5000000000) (559552701/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (571019283/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2339185317/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24814617981/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25146839053/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt97.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt97.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt97.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt97.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2355726679/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-11479009/50000000) := imul_px (-2355726679/10000000000) (-11479009/50000000) hp8 hc8 (by norm_num)
  have hi8 : (221676879/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2276185059/10000000000) := imul_nn (221676879/1000000000) (2276185059/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9064658981/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1880024957/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27031386771/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1713939007/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt98.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt98.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt98.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt98.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-494919949/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-603425449/2500000000) := imul_px (-494919949/2000000000) (-603425449/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (884006791/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1824600857/10000000000) := imul_nn (884006791/5000000000) (1824600857/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1647514809/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6986422989/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28799400353/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29247624969/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt99.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-631490203/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-308148957/1250000000) := imul_px (-631490203/2500000000) (-308148957/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1379717051/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (71657011/500000000) := imul_nn (1379717051/10000000000) (71657011/500000000) hp10 hs10 (by norm_num)
  have hS10 : (508012303/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4521231333/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7544779351/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30680765189/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt100.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt100.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt100.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt100.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-632475229/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2470644439/10000000000) := imul_px (-632475229/2500000000) (-2470644439/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1046828813/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1095799113/10000000000) := imul_nn (1046828813/10000000000) (1095799113/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (383549377/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1025293447/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31225946217/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15888282151/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp75 rp76 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt101.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt101.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt101.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt101.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1251684579/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-244598703/1000000000) := imul_px (-1251684579/5000000000) (-244598703/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (757340483/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (200499411/2500000000) := imul_nn (757340483/10000000000) (200499411/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-19383433/200000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-49425017/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (319832867/100000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16289280973/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp108 rp109 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt102.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt102.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt102.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt102.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-122758589/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-480010229/2000000000) := imul_px (-122758589/500000000) (-480010229/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (507280237/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (547456493/10000000000) := imul_nn (507280237/10000000000) (547456493/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-342434343/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2795451281/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32490566937/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33126018439/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (1266688861/10000000000) (15784083/100000000) hM hS13 (by norm_num)
  have e2 := imul_nn (37008786401/10000000000) (3788788359/1000000000) hT hI13 (by norm_num)
  have e3 := icmul (-1595861657/500000000) (-6240132977/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3179121061/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1653125401/2000000000) := iadd (3179121061/5000000000) (1653125401/2000000000) (iadd (19137737631/5000000000) (3946629189/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3916592799/10000000000) (-796048431/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-122152193/80000000) (-14722288143/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (6594643081/10000000000) (7116934409/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (737752187/2000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (137254683/250000000) := isub (737752187/2000000000) (137254683/250000000) (isub (675355959/625000000) (12084830401/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3179121061/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (737752187/2000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (69/128) (35/64) (183/160) (526193/2097152) (3179121061/5000000000) (737752187/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (9/8) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  rcases le_total t (363/320) with g1 | g1
  · 
    rcases le_total σ (69/128) with g2 | g2
    · 
      rcases le_total t (723/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (723/640) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (69/128) with g5 | g5
    · 
      rcases le_total t (729/640) with g6 | g6
      · 
        exact bx4 σ t h1 g5 g1 g6
      · 
        exact bx5 σ t h1 g5 g6 h4
    · 
      rcases le_total t (729/640) with g7 | g7
      · 
        exact bx6 σ t g5 h2 g1 g7
      · 
        exact bx7 σ t g5 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (35/64) → (9/8) ≤ |s.im| → |s.im| ≤ (183/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c69
end EM

#print axioms EM.RB_T120_c69.zeta_ne_zero_rect
