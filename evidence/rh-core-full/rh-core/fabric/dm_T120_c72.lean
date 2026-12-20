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

namespace RB_T120_c72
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

theorem pt0 : ((437276951/625000000) ≤ Real.cos (815/1024) ∧ Real.cos (815/1024) ≤ (6996431217/10000000000)) ∧ ((1786231197/2500000000) ≤ Real.sin (815/1024) ∧ Real.sin (815/1024) ≤ (7144924789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1520900261/5000000000) ≤ Real.cos (323/256) ∧ Real.cos (323/256) ≤ (3041800523/10000000000)) ∧ ((4763072789/5000000000) ≤ Real.sin (323/256) ∧ Real.sin (323/256) ≤ (9526145579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-214871757/10000000000) ≤ Real.cos (3261/2048) ∧ Real.cos (3261/2048) ≤ (-53717939/2500000000)) ∧ ((9997691239/10000000000) ≤ Real.sin (3261/2048) ∧ Real.sin (3261/2048) ≤ (249942281/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1369030787/5000000000) ≤ Real.cos (3785/2048) ∧ Real.cos (3785/2048) ≤ (-2738061573/10000000000)) ∧ ((961784897/1000000000) ≤ Real.sin (3785/2048) ∧ Real.sin (3785/2048) ≤ (9617848971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1169546139/2500000000) ≤ Real.cos (2107/1024) ∧ Real.cos (2107/1024) ≤ (-935636911/2000000000)) ∧ ((353529833/400000000) ≤ Real.sin (2107/1024) ∧ Real.sin (2107/1024) ≤ (4419122913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-6163246351/10000000000) ≤ Real.cos (4577/2048) ∧ Real.cos (4577/2048) ≤ (-123264927/200000000)) ∧ ((7874921867/10000000000) ≤ Real.sin (4577/2048) ∧ Real.sin (4577/2048) ≤ (1968730467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-911701093/1250000000) ≤ Real.cos (4891/2048) ∧ Real.cos (4891/2048) ≤ (-7293608743/10000000000)) ∧ ((3420645827/5000000000) ≤ Real.sin (4891/2048) ∧ Real.sin (4891/2048) ≤ (1368258331/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8149489917/10000000000) ≤ Real.cos (323/128) ∧ Real.cos (323/128) ≤ (-2037372479/2500000000)) ∧ ((2897663459/5000000000) ≤ Real.sin (323/128) ∧ Real.sin (323/128) ≤ (5795326919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-878987609/1000000000) ≤ Real.cos (677/256) ∧ Real.cos (677/256) ≤ (-8789876089/10000000000)) ∧ ((4768446113/10000000000) ≤ Real.sin (677/256) ∧ Real.sin (677/256) ≤ (2384223057/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-9257861863/10000000000) ≤ Real.cos (705/256) ∧ Real.cos (705/256) ≤ (-4628930931/5000000000)) ∧ ((945118833/2500000000) ≤ Real.sin (705/256) ∧ Real.sin (705/256) ≤ (3780475333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9589305923/10000000000) ≤ Real.cos (5845/2048) ∧ Real.cos (5845/2048) ≤ (-4794652961/5000000000)) ∧ ((2836408279/10000000000) ≤ Real.sin (5845/2048) ∧ Real.sin (5845/2048) ≤ (70910207/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9808939237/10000000000) ≤ Real.cos (6033/2048) ∧ Real.cos (6033/2048) ≤ (-2452234809/2500000000)) ∧ ((972716693/5000000000) ≤ Real.sin (6033/2048) ∧ Real.sin (6033/2048) ≤ (1945433387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9938645363/10000000000) ≤ Real.cos (6207/2048) ∧ Real.cos (6207/2048) ≤ (-4969322681/5000000000)) ∧ ((221208351/2000000000) ≤ Real.sin (6207/2048) ∧ Real.sin (6207/2048) ≤ (276510439/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9994966657/10000000000) ≤ Real.cos (6369/2048) ∧ Real.cos (6369/2048) ≤ (-78085677/78125000)) ∧ ((158620243/5000000000) ≤ Real.sin (6369/2048) ∧ Real.sin (6369/2048) ≤ (317240487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4995487311/5000000000) ≤ Real.cos (6521/2048) ∧ Real.cos (6521/2048) ≤ (-9990974621/10000000000)) ∧ ((-212382971/5000000000) ≤ Real.sin (6521/2048) ∧ Real.sin (6521/2048) ≤ (-424765941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((6961460623/10000000000) ≤ Real.cos (205/256) ∧ Real.cos (205/256) ≤ (435091289/625000000)) ∧ ((358950087/500000000) ≤ Real.sin (205/256) ∧ Real.sin (205/256) ≤ (7179001741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((1483642719/5000000000) ≤ Real.cos (325/256) ∧ Real.cos (325/256) ≤ (2967285439/10000000000)) ∧ ((954961869/1000000000) ≤ Real.sin (325/256) ∧ Real.sin (325/256) ≤ (9549618691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-312493663/10000000000) ≤ Real.cos (3281/2048) ∧ Real.cos (3281/2048) ≤ (-156246831/5000000000)) ∧ ((312347381/312500000) ≤ Real.sin (3281/2048) ∧ Real.sin (3281/2048) ≤ (9995116193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-712645039/2500000000) ≤ Real.cos (3809/2048) ∧ Real.cos (3809/2048) ≤ (-570116031/2000000000)) ∧ ((1198137831/1250000000) ≤ Real.sin (3809/2048) ∧ Real.sin (3809/2048) ≤ (9585102649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-2395004423/5000000000) ≤ Real.cos (265/128) ∧ Real.cos (265/128) ≤ (-958001769/2000000000)) ∧ ((438907209/500000000) ≤ Real.sin (265/128) ∧ Real.sin (265/128) ≤ (8778144181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-195947873/312500000) ≤ Real.cos (4605/2048) ∧ Real.cos (4605/2048) ≤ (-1254066387/2000000000)) ∧ ((7789925379/10000000000) ≤ Real.sin (4605/2048) ∧ Real.sin (4605/2048) ≤ (389496269/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-924129611/1250000000) ≤ Real.cos (4921/2048) ∧ Real.cos (4921/2048) ≤ (-7393036887/10000000000)) ∧ ((269348861/400000000) ≤ Real.sin (4921/2048) ∧ Real.sin (4921/2048) ≤ (3366860763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-329561737/400000000) ≤ Real.cos (325/128) ∧ Real.cos (325/128) ≤ (-257470107/312500000)) ∧ ((5667288897/10000000000) ≤ Real.sin (325/128) ∧ Real.sin (325/128) ≤ (2833644449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-8865567011/10000000000) ≤ Real.cos (5449/2048) ∧ Real.cos (5449/2048) ≤ (-886556701/1000000000)) ∧ ((185047979/400000000) ≤ Real.sin (5449/2048) ∧ Real.sin (5449/2048) ≤ (1156549869/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-4659672509/5000000000) ≤ Real.cos (2837/1024) ∧ Real.cos (2837/1024) ≤ (-9319345017/10000000000)) ∧ ((3626266459/10000000000) ≤ Real.sin (2837/1024) ∧ Real.sin (2837/1024) ≤ (181313323/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-1204547129/1250000000) ≤ Real.cos (735/256) ∧ Real.cos (735/256) ≤ (-9636377031/10000000000)) ∧ ((1336061161/5000000000) ≤ Real.sin (735/256) ∧ Real.sin (735/256) ≤ (2672122323/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((6936882403/10000000000) ≤ Real.cos (1647/2048) ∧ Real.cos (1647/2048) ≤ (1734220601/2500000000)) ∧ ((3601376907/5000000000) ≤ Real.sin (1647/2048) ∧ Real.sin (1647/2048) ≤ (1440550763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((2920621253/10000000000) ≤ Real.cos (1305/1024) ∧ Real.cos (1305/1024) ≤ (1460310627/5000000000)) ∧ ((956399349/1000000000) ≤ Real.sin (1305/1024) ∧ Real.sin (1305/1024) ≤ (9563993491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-375932503/10000000000) ≤ Real.cos (1647/1024) ∧ Real.cos (1647/1024) ≤ (-187966251/5000000000)) ∧ ((9992931239/10000000000) ≤ Real.sin (1647/1024) ∧ Real.sin (1647/1024) ≤ (249823281/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-2920706459/10000000000) ≤ Real.cos (239/128) ∧ Real.cos (239/128) ≤ (-1460353229/5000000000)) ∧ ((956396747/1000000000) ≤ Real.sin (239/128) ∧ Real.sin (239/128) ≤ (9563967471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-2431354221/5000000000) ≤ Real.cos (4257/2048) ∧ Real.cos (4257/2048) ≤ (-4862708441/10000000000)) ∧ ((8738081403/10000000000) ≤ Real.sin (4257/2048) ∧ Real.sin (4257/2048) ≤ (2184520351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-6338555013/10000000000) ≤ Real.cos (4623/2048) ∧ Real.cos (4623/2048) ≤ (-1584638753/2500000000)) ∧ ((61876119/80000000) ≤ Real.sin (4623/2048) ∧ Real.sin (4623/2048) ≤ (1933628719/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-7458442317/10000000000) ≤ Real.cos (4941/2048) ∧ Real.cos (4941/2048) ≤ (-1864610579/2500000000)) ∧ ((166530099/250000000) ≤ Real.sin (4941/2048) ∧ Real.sin (4941/2048) ≤ (6661203961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-8296721123/10000000000) ≤ Real.cos (5221/2048) ∧ Real.cos (5221/2048) ≤ (-4148360561/5000000000)) ∧ ((348906879/625000000) ≤ Real.sin (5221/2048) ∧ Real.sin (5221/2048) ≤ (1116502013/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-8914750043/10000000000) ≤ Real.cos (5471/2048) ∧ Real.cos (5471/2048) ≤ (-4457375021/5000000000)) ∧ ((4530698807/10000000000) ≤ Real.sin (5471/2048) ∧ Real.sin (5471/2048) ≤ (566337351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-9667028579/10000000000) ≤ Real.cos (369/128) ∧ Real.cos (369/128) ≤ (-4833514289/5000000000)) ∧ ((511803027/2000000000) ≤ Real.sin (369/128) ∧ Real.sin (369/128) ≤ (79969223/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((3473712933/5000000000) ≤ Real.cos (411/512) ∧ Real.cos (411/512) ≤ (6947425867/10000000000)) ∧ ((7192584641/10000000000) ≤ Real.sin (411/512) ∧ Real.sin (411/512) ≤ (3596292321/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((73599053/250000000) ≤ Real.cos (2605/2048) ∧ Real.cos (2605/2048) ≤ (2943962121/10000000000)) ∧ ((9556834571/10000000000) ≤ Real.sin (2605/2048) ∧ Real.sin (2605/2048) ≤ (2389208643/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-341774847/10000000000) ≤ Real.cos (3287/2048) ∧ Real.cos (3287/2048) ≤ (-170887423/5000000000)) ∧ ((9994157791/10000000000) ≤ Real.sin (3287/2048) ∧ Real.sin (3287/2048) ≤ (312317431/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-2883325023/10000000000) ≤ Real.cos (477/256) ∧ Real.cos (477/256) ≤ (-1441662511/5000000000)) ∧ ((2393825871/2500000000) ≤ Real.sin (477/256) ∧ Real.sin (477/256) ≤ (1915060697/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-126090087/200000000) ≤ Real.cos (2307/1024) ∧ Real.cos (2307/1024) ≤ (-6304504349/10000000000)) ∧ ((7762295079/10000000000) ≤ Real.sin (2307/1024) ∧ Real.sin (2307/1024) ≤ (194057377/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-475253/640000) ≤ Real.cos (4931/2048) ∧ Real.cos (4931/2048) ≤ (-1856457031/2500000000)) ∧ ((837192823/1250000000) ≤ Real.sin (4931/2048) ∧ Real.sin (4931/2048) ≤ (1339508517/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-129165897/156250000) ≤ Real.cos (2605/1024) ∧ Real.cos (2605/1024) ≤ (-8266617407/10000000000)) ∧ ((5626991793/10000000000) ≤ Real.sin (2605/1024) ∧ Real.sin (2605/1024) ≤ (2813495897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-373617303/400000000) ≤ Real.cos (2843/1024) ∧ Real.cos (2843/1024) ≤ (-4670216287/5000000000)) ∧ ((1785799493/5000000000) ≤ Real.sin (2843/1024) ∧ Real.sin (2843/1024) ≤ (3571598987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-965186849/1000000000) ≤ Real.cos (1473/512) ∧ Real.cos (1473/512) ≤ (-9651868489/10000000000)) ∧ ((653903407/2500000000) ≤ Real.sin (1473/512) ∧ Real.sin (1473/512) ≤ (2615613629/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-4926336707/5000000000) ≤ Real.cos (3041/1024) ∧ Real.cos (3041/1024) ≤ (-9852673413/10000000000)) ∧ ((1710212443/10000000000) ≤ Real.sin (3041/1024) ∧ Real.sin (3041/1024) ≤ (427553111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (183/160) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (25969/32768) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (26191/32768) := imul_nn (25969/32768) (26191/32768) hT hL2 (by norm_num)
  have hd2 := dtrig _ (815/1024) (111/32768) (by norm_num) hx2
  have hc2 : (697218799/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7020634301/10000000000) := cos_encl2 _ (815/1024) (isub (697218799/1000000000) (7020634301/10000000000) (imul_nn (3498195537/5000000000) (6996431217/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6050771/2500000000) (6050771/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1780295931/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7168624859/10000000000) := sin_encl2 _ (815/1024) (iadd (1780295931/2500000000) (7168624859/10000000000) (imul_nn (3572441897/5000000000) (7144924789/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2370007/1000000000) (2370007/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (37083563/78125000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4805633657/10000000000) := imul_nn (37083563/78125000) (4805633657/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4848133011/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2453466697/5000000000) := imul_nn (4848133011/10000000000) (2453466697/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (115208563/78125000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14805633657/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4848133011/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2453466697/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1328441/1048576) := imul_nn (1317575/1048576) (1328441/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (323/256) (5433/1048576) (by norm_num) hx3
  have hc3 : (2992401753/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3091158461/10000000000) := cos_encl2 _ (323/256) (isub (2992401753/10000000000) (3091158461/10000000000) (imul_nn (3041759691/10000000000) (3041800523/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24678969/5000000000) (24678969/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2377564297/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9541906099/10000000000) := sin_encl2 _ (323/256) (iadd (2377564297/2500000000) (9541906099/10000000000) (imul_nn (2381504427/2500000000) (9526145579/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-394013/250000000) (394013/250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (813460753/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (67804061/400000000) := imul_nn (813460753/5000000000) (67804061/400000000) hp3 hc3 (by norm_num)
  have hi3 : (646322053/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5232504183/10000000000) := imul_nn (646322053/1250000000) (5232504183/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1637361757/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8250367591/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2003741887/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10139437577/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676669/1048576) := imul_nn (1662595/1048576) (1676669/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3261/2048) (7037/1048576) (by norm_num) hx4
  have hc4 : (-11278653/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772349/10000000000) := cos_encl2 _ (3261/2048) (isub (-11278653/400000000) (-147772349/10000000000) (imul_py (-214871757/10000000000) (-214866917/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-8386821/1250000000) (8386821/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (312375753/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999566623/5000000000) := sin_encl2 _ (3261/2048) (iadd (312375753/312500000) (4999566623/5000000000) (imul_nn (4998733051/5000000000) (249942281/250000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-721003/5000000000) (721003/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-132113077/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-34245847/5000000000) := imul_px (-132113077/10000000000) (-34245847/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2316551887/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1171253571/2500000000) := imul_nn (2316551887/5000000000) (1171253571/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (16241504493/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (513507609/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14651813209/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14824451861/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1929805/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1929805/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3785/2048) (8115/1048576) (by norm_num) hx5
  have hc5 : (-2812494753/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1331773199/5000000000) := cos_encl2 _ (3785/2048) (isub (-2812494753/10000000000) (-1331773199/5000000000) (imul_py (-1369030787/5000000000) (-2737979577/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74433179/10000000000) (74433179/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1919274181/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4819519507/5000000000) := sin_encl2 _ (3785/2048) (iadd (1919274181/2000000000) (4819519507/5000000000) (imul_nn (2404390237/2500000000) (9617848971/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-21190043/10000000000) (21190043/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-46655477/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4363251/40000000) := imul_px (-46655477/400000000) (-4363251/40000000) hp5 hc5 (by norm_num)
  have hi5 : (1965019973/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (799492981/2000000000) := imul_nn (1965019973/5000000000) (799492981/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (29443589/19531250) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7670715369/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3716370631/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9410958383/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2148649/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166487/1048576) := imul_nn (2148649/1048576) (2166487/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2107/1024) (8919/1048576) (by norm_num) hx6
  have hc6 : (-950672219/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-920567757/2000000000) := cos_encl2 _ (2107/1024) (isub (-950672219/2000000000) (-920567757/2000000000) (imul_py (-1169546139/2500000000) (-1169503831/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-75176539/10000000000) (75176539/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8798134303/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2219509407/2500000000) := sin_encl2 _ (2107/1024) (iadd (8798134303/10000000000) (2219509407/2500000000) (imul_nn (1767585221/2000000000) (4419122913/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19895901/5000000000) (19895901/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-6969627/39062500) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-851853309/5000000000) := imul_px (-6969627/39062500) (-851853309/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3256564121/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3332465603/10000000000) := imul_nn (3256564121/10000000000) (3332465603/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (51917551/39062500) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (340943103/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5459604319/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22154382369/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2333747/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2353101/1048576) := imul_nn (2333747/1048576) (2353101/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4577/2048) (9677/1048576) (by norm_num) hx7
  have hc7 : (-6235921693/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6090308549/10000000000) := cos_encl2 _ (4577/2048) (isub (-6235921693/10000000000) (-6090308549/10000000000) (imul_py (-6163246351/10000000000) (-6162983891/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36337671/5000000000) (36337671/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3908853863/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7931800659/10000000000) := sin_encl2 _ (4577/2048) (iadd (3908853863/5000000000) (7931800659/10000000000) (imul_nn (7874586517/10000000000) (1968730467/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-56878791/10000000000) (56878791/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-107574137/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-413907969/2000000000) := imul_px (-107574137/500000000) (-413907969/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1328262559/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2736585393/10000000000) := imul_nn (1328262559/5000000000) (2736585393/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2784852579/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (462727371/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12247471197/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12445483881/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (628623/262144) := imul_nn (623473/262144) (628623/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4891/2048) (2575/262144) (by norm_num) hx8
  have hc8 : (-1472161939/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3613027959/5000000000) := cos_encl2 _ (4891/2048) (isub (-1472161939/2000000000) (-3613027959/5000000000) (imul_py (-911701093/1250000000) (-7293256869/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-67200951/10000000000) (67200951/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6769317609/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6912935647/10000000000) := sin_encl2 _ (4891/2048) (iadd (6769317609/10000000000) (6912935647/10000000000) (imul_nn (6840961601/10000000000) (1368258331/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8955499/1250000000) (8955499/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2360741461/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1140088063/5000000000) := imul_px (-2360741461/10000000000) (-1140088063/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (26700659/125000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2217100357/10000000000) := imul_nn (26700659/125000000) (2217100357/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1755733771/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9288008149/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13315497557/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27108068119/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1317575/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1328441/524288) := imul_nn (1317575/524288) (1328441/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (323/128) (5433/524288) (by norm_num) hx9
  have hc9 : (-4104772359/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-505562347/625000000) := cos_encl2 _ (323/128) (isub (-4104772359/5000000000) (-505562347/625000000) (imul_py (-8149489917/10000000000) (-8149052353/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-60054801/10000000000) (60054801/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2855282823/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1469944257/2500000000) := sin_encl2 _ (323/128) (iadd (2855282823/5000000000) (1469944257/2500000000) (imul_nn (1159003151/2000000000) (5795326919/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-84450109/10000000000) (84450109/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-15429361/62500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1195523451/5000000000) := imul_px (-15429361/62500000) (-1195523451/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (16880003/100000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (884055869/5000000000) := imul_nn (16880003/100000000) (884055869/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1261994219/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6896961247/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14159497707/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28876179857/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1392237/524288) := imul_nn (1380755/524288) (1392237/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (677/256) (5741/524288) (by norm_num) hx10
  have hc10 : (-8842090997/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737134209/10000000000) := cos_encl2 _ (677/256) (isub (-8842090997/10000000000) (-8737134209/10000000000) (imul_py (-878987609/1000000000) (-2197337279/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-52214907/10000000000) (52214907/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (583988789/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1216174009/2500000000) := sin_encl2 _ (677/256) (iadd (583988789/1250000000) (1216174009/2500000000) (imul_nn (2384080117/5000000000) (2384223057/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48124961/5000000000) (48124961/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2510037413/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2436022473/10000000000) := imul_px (-2510037413/10000000000) (-2436022473/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1302587123/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1380959443/10000000000) := imul_nn (1302587123/10000000000) (1380959443/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1899966841/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2230469387/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29621582537/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (302571393/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (359477/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (362443/131072) := imul_nn (359477/131072) (362443/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (705/256) (1483/131072) (by norm_num) hx11
  have hc11 : (-2325158911/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4607247753/5000000000) := cos_encl2 _ (705/256) (isub (-2325158911/2500000000) (-4607247753/5000000000) (imul_py (-9257861863/10000000000) (-9257269287/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-42773781/10000000000) (42773781/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (57429473/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3885222413/10000000000) := sin_encl2 _ (705/256) (iadd (57429473/156250000) (3885222413/10000000000) (imul_nn (472529169/1250000000) (3780475333/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-2618677/250000000) (2618677/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-626529057/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1218410897/5000000000) := imul_px (-626529057/2500000000) (-1218410897/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (972001673/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (65431139/625000000) := imul_nn (972001673/10000000000) (65431139/625000000) hp11 hs11 (by norm_num)
  have hS11 : (646908727/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (101205849/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3059358421/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7826009381/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1502555/524288) := imul_nn (1490085/524288) (1502555/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5845/2048) (6235/524288) (by norm_num) hx12
  have hc12 : (-1924607479/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1910979271/2000000000) := cos_encl2 _ (5845/2048) (isub (-1924607479/2000000000) (-1910979271/2000000000) (imul_py (-9589305923/10000000000) (-9588627827/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2108217/625000000) (2108217/625000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2722168623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2950447363/10000000000) := sin_encl2 _ (5845/2048) (iadd (2722168623/10000000000) (2950447363/10000000000) (imul_nn (1418103853/5000000000) (70910207/250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-114039083/10000000000) (114039083/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2472493397/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-601945737/2500000000) := imul_px (-2472493397/10000000000) (-601945737/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (342985991/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (758072667/10000000000) := imul_nn (342985991/5000000000) (758072667/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1178675943/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-23979123/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (977486131/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32062110191/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1538083/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1550813/524288) := imul_nn (1538083/524288) (1550813/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6033/2048) (6365/524288) (by norm_num) hx13
  have hc13 : (-2458139333/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9784598289/10000000000) := cos_encl2 _ (6033/2048) (isub (-2458139333/2500000000) (-9784598289/10000000000) (imul_py (-9808939237/10000000000) (-153253381/156250000) pt33.1 hd13.1 (by norm_num)) (imul_px (-4723619/2000000000) (4723619/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1826206809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1032258299/5000000000) := sin_encl2 _ (6033/2048) (iadd (1826206809/10000000000) (1032258299/5000000000) (imul_nn (97264501/500000000) (1945433387/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-119083211/10000000000) (119083211/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2418126257/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-235858913/1000000000) := imul_px (-2418126257/10000000000) (-235858913/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (440209337/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (126931927/2500000000) := imul_nn (440209337/10000000000) (126931927/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-17984011/50000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1371127549/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31719765529/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32569837899/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (791245/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (797747/262144) := imul_nn (791245/262144) (797747/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6207/2048) (3251/262144) (by norm_num) hx14
  have hc14 : (-995236203/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9924164417/10000000000) := cos_encl2 _ (6207/2048) (isub (-995236203/1000000000) (-9924164417/10000000000) (imul_py (-9938645363/10000000000) (-2484470271/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-13716667/10000000000) (13716667/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (491350893/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (122929667/1000000000) := sin_encl2 _ (6207/2048) (iadd (491350893/5000000000) (122929667/1000000000) (imul_nn (11059567/100000000) (276510439/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-61627457/5000000000) (61627457/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1175188751/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2295888641/10000000000) := imul_px (-1175188751/5000000000) (-2295888641/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (227341443/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (145157061/5000000000) := imul_nn (227341443/10000000000) (145157061/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2973589851/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5038143739/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7986776743/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32860152021/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1623723/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1637205/524288) := imul_nn (1623723/524288) (1637205/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6369/2048) (6741/524288) (by norm_num) hx15
  have hc15 : (-9999045557/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9990061603/10000000000) := cos_encl2 _ (6369/2048) (isub (-9999045557/10000000000) (-9990061603/10000000000) (imul_py (-9994966657/10000000000) (-9994140503/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-40789/100000000) (40789/100000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (188704607/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (445750143/10000000000) := sin_encl2 _ (6369/2048) (iadd (188704607/10000000000) (445750143/10000000000) (imul_nn (317214263/10000000000) (317240487/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16063707/1250000000) (16063707/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1136982989/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-444871717/2000000000) := imul_px (-1136982989/5000000000) (-444871717/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (10504107/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (50685871/5000000000) := imul_nn (10504107/2500000000) (50685871/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-102764321/125000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1815625581/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (159945617/50000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32961523763/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1662529/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1676223/524288) := imul_nn (1662529/524288) (1676223/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6521/2048) (6847/524288) (by norm_num) hx16
  have hc16 : (-9996521903/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9984575341/10000000000) := cos_encl2 _ (6521/2048) (isub (-9996521903/10000000000) (-9984575341/10000000000) (imul_py (-4995487311/5000000000) (-4995061311/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5547281/10000000000) (5547281/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-111048847/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-11770057/400000000) := sin_encl2 _ (6521/2048) (iadd (-111048847/2000000000) (-11770057/400000000) (imul_py (-212382971/5000000000) (-212364859/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-130478293/10000000000) (130478293/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2194553001/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1072479379/5000000000) := imul_px (-2194553001/10000000000) (-1072479379/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-121893687/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-63213221/10000000000) := imul_px (-121893687/10000000000) (-63213221/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-10415698681/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-4703730541/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31867229713/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16449155271/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (4189260013/10000000000) (943922693/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (2278008999/625000000) (4741983043/1250000000) hT hI16 (by norm_num)
  have e3 := icmul (-2194553001/625000000) (-1072479379/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (5524555981/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (8336137681/10000000000) := iadd (5524555981/10000000000) (8336137681/10000000000) (iadd (40637403997/10000000000) (42655477809/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6005301271/5000000000) (-2689945903/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-2981409393/2000000000) (-14190875731/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-121893687/625000000) (-63213221/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (127667389/400000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1219512469/2000000000) := isub (127667389/400000000) (1219512469/2000000000) (isub (2180273189/10000000000) (4147263353/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5524555981/10000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (127667389/400000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (35/64) (71/128) (369/320) (1841565/8388608) (5524555981/10000000000) (127667389/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (183/160) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (25969/32768) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (26191/32768) := imul_nn (25969/32768) (26191/32768) hT hL2 (by norm_num)
  have hd2 := dtrig _ (815/1024) (111/32768) (by norm_num) hx2
  have hc2 : (697218799/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7020634301/10000000000) := cos_encl2 _ (815/1024) (isub (697218799/1000000000) (7020634301/10000000000) (imul_nn (3498195537/5000000000) (6996431217/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6050771/2500000000) (6050771/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1780295931/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7168624859/10000000000) := sin_encl2 _ (815/1024) (iadd (1780295931/2500000000) (7168624859/10000000000) (imul_nn (3572441897/5000000000) (7144924789/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2370007/1000000000) (2370007/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2360530459/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2389840309/5000000000) := imul_nn (2360530459/5000000000) (2389840309/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2410975021/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4880433281/10000000000) := imul_nn (2410975021/5000000000) (4880433281/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7360530459/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7389840309/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2410975021/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4880433281/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1328441/1048576) := imul_nn (1317575/1048576) (1328441/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (323/256) (5433/1048576) (by norm_num) hx3
  have hc3 : (2992401753/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3091158461/10000000000) := cos_encl2 _ (323/256) (isub (2992401753/10000000000) (3091158461/10000000000) (imul_nn (3041759691/10000000000) (3041800523/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24678969/5000000000) (24678969/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2377564297/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9541906099/10000000000) := sin_encl2 _ (323/256) (iadd (2377564297/2500000000) (9541906099/10000000000) (imul_nn (2381504427/2500000000) (9526145579/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-394013/250000000) (394013/250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (32260351/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1680614889/10000000000) := imul_nn (32260351/200000000) (1680614889/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (512638777/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5187786281/10000000000) := imul_nn (512638777/1000000000) (5187786281/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4083519617/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16460295507/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2487084453/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5034109781/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676669/1048576) := imul_nn (1662595/1048576) (1676669/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3261/2048) (7037/1048576) (by norm_num) hx4
  have hc4 : (-11278653/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772349/10000000000) := cos_encl2 _ (3261/2048) (isub (-11278653/400000000) (-147772349/10000000000) (imul_py (-214871757/10000000000) (-214866917/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-8386821/1250000000) (8386821/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (312375753/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999566623/5000000000) := sin_encl2 _ (3261/2048) (iadd (312375753/312500000) (4999566623/5000000000) (imul_nn (4998733051/5000000000) (249942281/250000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-721003/5000000000) (721003/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-13068997/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-67753899/10000000000) := imul_px (-13068997/1000000000) (-67753899/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2291597897/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4634547829/10000000000) := imul_nn (2291597897/5000000000) (4634547829/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8101694249/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2049067701/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7265766803/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14702767391/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (1929805/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1929805/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3785/2048) (8115/1048576) (by norm_num) hx5
  have hc5 : (-2812494753/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1331773199/5000000000) := cos_encl2 _ (3785/2048) (isub (-2812494753/10000000000) (-1331773199/5000000000) (imul_py (-1369030787/5000000000) (-2737979577/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74433179/10000000000) (74433179/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1919274181/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4819519507/5000000000) := sin_encl2 _ (3785/2048) (iadd (1919274181/2000000000) (4819519507/5000000000) (imul_nn (2404390237/2500000000) (9617848971/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-21190043/10000000000) (21190043/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-575906501/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1077182909/10000000000) := imul_px (-575906501/5000000000) (-1077182909/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (485116701/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (197375843/500000000) := imul_nn (485116701/1250000000) (197375843/500000000) hp5 hs5 (by norm_num)
  have hS5 : (1881446937/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15315358699/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9206233607/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18650284251/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6 : (2148649/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166487/1048576) := imul_nn (2148649/1048576) (2166487/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2107/1024) (8919/1048576) (by norm_num) hx6
  have hc6 : (-950672219/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-920567757/2000000000) := cos_encl2 _ (2107/1024) (isub (-950672219/2000000000) (-920567757/2000000000) (imul_py (-1169546139/2500000000) (-1169503831/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-75176539/10000000000) (75176539/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8798134303/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2219509407/2500000000) := sin_encl2 _ (2107/1024) (iadd (8798134303/10000000000) (2219509407/2500000000) (imul_nn (1767585221/2000000000) (4419122913/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19895901/5000000000) (19895901/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-54981961/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-26250377/156250000) := imul_px (-54981961/312500000) (-26250377/156250000) hp6 hc6 (by norm_num)
  have hi6 : (321129603/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3286142391/10000000000) := imul_nn (321129603/1000000000) (3286142391/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1661519093/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13635334571/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5405940811/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10968213321/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (2333747/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2353101/1048576) := imul_nn (2333747/1048576) (2353101/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4577/2048) (9677/1048576) (by norm_num) hx7
  have hc7 : (-6235921693/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6090308549/10000000000) := cos_encl2 _ (4577/2048) (isub (-6235921693/10000000000) (-6090308549/10000000000) (imul_py (-6163246351/10000000000) (-6162983891/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36337671/5000000000) (36337671/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3908853863/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7931800659/10000000000) := sin_encl2 _ (4577/2048) (iadd (3908853863/5000000000) (7931800659/10000000000) (imul_nn (7874586517/10000000000) (1968730467/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-56878791/10000000000) (56878791/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1059511159/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-407663169/2000000000) := imul_px (-1059511159/5000000000) (-407663169/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2616445029/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (539059451/2000000000) := imul_nn (2616445029/10000000000) (539059451/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (5586565213/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5798509363/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24240208273/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24631723897/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (628623/262144) := imul_nn (623473/262144) (628623/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4891/2048) (2575/262144) (by norm_num) hx8
  have hc8 : (-1472161939/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3613027959/5000000000) := cos_encl2 _ (4891/2048) (isub (-1472161939/2000000000) (-3613027959/5000000000) (imul_py (-911701093/1250000000) (-7293256869/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-67200951/10000000000) (67200951/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6769317609/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6912935647/10000000000) := sin_encl2 _ (4891/2048) (iadd (6769317609/10000000000) (6912935647/10000000000) (imul_nn (6840961601/10000000000) (1368258331/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8955499/1250000000) (8955499/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2322699767/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-448686511/2000000000) := imul_px (-2322699767/10000000000) (-448686511/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (420326321/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1090686669/5000000000) := imul_nn (420326321/2000000000) (1090686669/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8850430659/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9353586171/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13170919939/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5362619447/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9 : (1317575/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1328441/524288) := imul_nn (1317575/524288) (1328441/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (323/128) (5433/524288) (by norm_num) hx9
  have hc9 : (-4104772359/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-505562347/625000000) := cos_encl2 _ (323/128) (isub (-4104772359/5000000000) (-505562347/625000000) (imul_py (-8149489917/10000000000) (-8149052353/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-60054801/10000000000) (60054801/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2855282823/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1469944257/2500000000) := sin_encl2 _ (323/128) (iadd (2855282823/5000000000) (1469944257/2500000000) (imul_nn (1159003151/2000000000) (5795326919/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-84450109/10000000000) (84450109/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1213341093/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1175176343/5000000000) := imul_px (-1213341093/5000000000) (-1175176343/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (66370861/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1738019667/10000000000) := imul_nn (66370861/400000000) (1738019667/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6423748473/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1400646697/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28001111403/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14275558451/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1392237/524288) := imul_nn (1380755/524288) (1392237/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (677/256) (5741/524288) (by norm_num) hx10
  have hc10 : (-8842090997/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737134209/10000000000) := cos_encl2 _ (677/256) (isub (-8842090997/10000000000) (-8737134209/10000000000) (imul_py (-878987609/1000000000) (-2197337279/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-52214907/10000000000) (52214907/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (583988789/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1216174009/2500000000) := sin_encl2 _ (677/256) (iadd (583988789/1250000000) (1216174009/2500000000) (imul_nn (2384080117/5000000000) (2384223057/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48124961/5000000000) (48124961/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-308161047/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2392592543/10000000000) := imul_px (-308161047/1250000000) (-2392592543/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1279364321/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (21192807/156250000) := imul_nn (1279364321/10000000000) (21192807/156250000) hp10 hs10 (by norm_num)
  have hS10 : (3958460097/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2305320471/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7320118931/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (598149131/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11 : (359477/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (362443/131072) := imul_nn (359477/131072) (362443/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (705/256) (1483/131072) (by norm_num) hx11
  have hc11 : (-2325158911/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4607247753/5000000000) := cos_encl2 _ (705/256) (isub (-2325158911/2500000000) (-4607247753/5000000000) (imul_py (-9257861863/10000000000) (-9257269287/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-42773781/10000000000) (42773781/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (57429473/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3885222413/10000000000) := sin_encl2 _ (705/256) (iadd (57429473/156250000) (3885222413/10000000000) (imul_nn (472529169/1250000000) (3780475333/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-2618677/250000000) (2618677/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2459604779/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2391596817/10000000000) := imul_px (-2459604779/10000000000) (-2391596817/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (953962293/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1027468657/10000000000) := imul_nn (953962293/10000000000) (1027468657/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (749427659/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (17752353/80000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30234438017/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30934925207/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1502555/524288) := imul_nn (1490085/524288) (1502555/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5845/2048) (6235/524288) (by norm_num) hx12
  have hc12 : (-1924607479/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1910979271/2000000000) := cos_encl2 _ (5845/2048) (isub (-1924607479/2000000000) (-1910979271/2000000000) (imul_py (-9589305923/10000000000) (-9588627827/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2108217/625000000) (2108217/625000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2722168623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2950447363/10000000000) := sin_encl2 _ (5845/2048) (iadd (2722168623/10000000000) (2950447363/10000000000) (imul_nn (1418103853/5000000000) (70910207/250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-114039083/10000000000) (114039083/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-606239249/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1180745481/5000000000) := imul_px (-606239249/2500000000) (-1180745481/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (672783499/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (23234309/312500000) := imul_nn (672783499/10000000000) (23234309/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-463050839/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-142446837/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7726805379/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6335684619/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (62320491/10000000000) (206202327/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (2209383413/625000000) (570768463/156250000) hT hI12 (by norm_num)
  have e3 := icmul (-1818717747/625000000) (-3542236443/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6312971147/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (4301847371/5000000000) := iadd (6312971147/10000000000) (4301847371/5000000000) (iadd (35412455099/10000000000) (18470793143/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-533955499/5000000000) (-162923569/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-2821359557/2000000000) (-13521909413/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (2018350497/2500000000) (69702927/78125000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3532023759/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (1467618057/2500000000) := isub (3532023759/10000000000) (1467618057/2500000000) (isub (2490799683/2000000000) (1742984277/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6312971147/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3532023759/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (71/128) (9/16) (369/320) (2113887/8388608) (6312971147/10000000000) (3532023759/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt67.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt67.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1182703453/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4773747467/10000000000) := imul_nn (1182703453/2500000000) (4773747467/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (304948517/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4922393501/10000000000) := imul_nn (304948517/625000000) (4922393501/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3682703453/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14773747467/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (304948517/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4922393501/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt68.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt68.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt68.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt68.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3123579/19531250) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (820640799/5000000000) := imul_nn (3123579/19531250) (820640799/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2593805729/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5241117361/10000000000) := imul_nn (2593805729/5000000000) (5241117361/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (816504313/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3283005813/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1006678773/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5081755431/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt69.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt69.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt69.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt69.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-81358993/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-64356153/5000000000) := imul_px (-81358993/5000000000) (-64356153/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2316075363/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1170910447/2500000000) := imul_nn (2316075363/5000000000) (1170910447/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (8083684137/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16286316759/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1837367307/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (296943053/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt70.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt70.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt70.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt70.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1198004971/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-143971811/1250000000) := imul_px (-1198004971/10000000000) (-143971811/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (3920747079/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (198990123/500000000) := imul_nn (3920747079/10000000000) (198990123/500000000) hp5 hs5 (by norm_num)
  have hS5 : (14969363303/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15134542271/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3723937107/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1882695511/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt71.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt71.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt71.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt71.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1811850869/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1759293099/10000000000) := imul_px (-1811850869/10000000000) (-1759293099/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (40520909/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3302538171/10000000000) := imul_nn (40520909/125000000) (3302538171/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6578756217/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3343812293/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4372271651/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22129493281/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt72.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt72.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt72.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt72.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-435174619/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2647951/12500000) := imul_px (-435174619/2000000000) (-2647951/12500000) hp7 hc7 (by norm_num)
  have hi7 : (2637131401/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (539542547/2000000000) := imul_nn (2637131401/10000000000) (539542547/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (10981639339/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2814222093/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3062311207/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (193962547/78125000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt73.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt73.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt73.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt73.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-595456041/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1161132133/5000000000) := imul_px (-595456041/2500000000) (-1161132133/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (422637023/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (434284471/2000000000) := imul_nn (422637023/2000000000) (434284471/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (343992607/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4467312053/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26611674771/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26998628371/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt74.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt74.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt74.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt74.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-497350217/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-606584381/2500000000) := imul_px (-497350217/2000000000) (-606584381/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (332412227/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (171756407/1000000000) := imul_nn (332412227/2000000000) (171756407/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (611306409/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3254143291/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14136867953/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28716192441/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt75.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt75.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt75.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt75.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-63097357/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-616182417/2500000000) := imul_px (-63097357/250000000) (-616182417/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1276284923/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (663520193/5000000000) := imul_nn (1276284923/10000000000) (663520193/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (358916981/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2021778457/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29550020829/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30043232827/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt76.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt76.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt76.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt76.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-629207681/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-122947021/500000000) := imul_px (-629207681/2500000000) (-122947021/500000000) hp11 hc11 (by norm_num)
  have hi11 : (944659971/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (495850289/5000000000) := imul_nn (944659971/10000000000) (495850289/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (536169543/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (792308247/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (38118351/12500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6206986681/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt77.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt77.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt77.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt77.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-620003587/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1212128827/5000000000) := imul_px (-620003587/2500000000) (-1212128827/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (658870091/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (701323633/10000000000) := imul_nn (658870091/10000000000) (701323633/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-703837631/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-20991029/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31153550891/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (15868128519/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (23368919/625000000) (318926427/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (35923938371/10000000000) (18372317551/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1860010761/625000000) (-3636386481/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6537668899/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (2072849027/2500000000) := iadd (6537668899/10000000000) (2072849027/2500000000) (iadd (1451913643/400000000) (9345621989/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-325964803/2000000000) (-242052803/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-14380491471/10000000000) (-13873065631/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1976610273/2500000000) (2103970899/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (191367901/500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5505839167/10000000000) := isub (191367901/500000000) (5505839167/10000000000) (isub (765202601/625000000) (13412280259/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6537668899/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (191367901/500000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (35/64) (71/128) (741/640) (4310651/16777216) (6537668899/10000000000) (191367901/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt78.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt78.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4714488149/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (14864109/31250000) := imul_nn (4714488149/10000000000) (14864109/31250000) hp2 hc2 (by norm_num)
  have hi2 : (4895795713/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4938201187/10000000000) := imul_nn (4895795713/10000000000) (4938201187/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14714488149/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (46114109/31250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4895795713/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4938201187/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt79.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (314746403/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1615863601/10000000000) := imul_nn (314746403/2000000000) (1615863601/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (51954493/100000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1312244241/2500000000) := imul_nn (51954493/100000000) (1312244241/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (4072055041/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16372378481/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10091245013/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10187178151/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt80.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-191732683/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-158817209/10000000000) := imul_px (-191732683/10000000000) (-158817209/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4631064299/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4682694971/10000000000) := imul_nn (4631064299/10000000000) (4682694971/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16096487481/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2026695159/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (230036083/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7434936561/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt81.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-38321043/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1181298207/10000000000) := imul_px (-38321043/312500000) (-1181298207/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (978053807/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3970915167/10000000000) := imul_nn (978053807/2500000000) (3970915167/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2974042821/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3006452613/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (931726227/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18840788289/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt82.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt82.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1839398313/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-892973021/5000000000) := imul_px (-1839398313/10000000000) (-892973021/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3226552483/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (821948587/2500000000) := imul_nn (3226552483/10000000000) (821948587/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (814425987/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13246317023/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21861077023/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22128582637/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-43993871/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1070631839/5000000000) := imul_px (-43993871/200000000) (-1070631839/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2617893023/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2679009443/10000000000) := imul_nn (2617893023/10000000000) (2679009443/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5415561121/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2221010669/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12239485023/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (310094901/125000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt84.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2402723813/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2342978213/10000000000) := imul_px (-2402723813/10000000000) (-2342978213/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2090157/10000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2148312423/10000000000) := imul_nn (2090157/10000000) (2148312423/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8428398429/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2190518783/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13284563523/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26955904503/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt85.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt85.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-625970293/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-122179877/500000000) := imul_px (-625970293/2500000000) (-122179877/500000000) hp9 hc9 (by norm_num)
  have hi9 : (1637022317/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1692049417/10000000000) := imul_nn (1637022317/10000000000) (1692049417/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5924517257/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (789809699/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28206149363/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (11190607/3906250) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt86.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-317205167/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2478653893/10000000000) := imul_px (-317205167/1250000000) (-2478653893/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1249711791/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (649938199/5000000000) := imul_nn (1249711791/10000000000) (649938199/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3386875921/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3839823699/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14727930577/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (14973915159/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-126374531/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2469706479/10000000000) := imul_px (-126374531/500000000) (-2469706479/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (458418607/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (481762459/5000000000) := imul_nn (458418607/5000000000) (481762459/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (859385301/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (68505861/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (118643353/39062500) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7727838809/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt88.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2487670123/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2432198013/10000000000) := imul_px (-2487670123/10000000000) (-2432198013/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (630494321/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (672134129/10000000000) := imul_nn (630494321/10000000000) (672134129/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-814142411/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1062080793/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31003192689/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6316697873/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (472957853/10000000000) (9222707/125000000) hM hS12 (by norm_num)
  have e2 := imul_nn (7179176807/2000000000) (36715806387/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-7463010369/2500000000) (-7296594039/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (1629200103/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8267246791/10000000000) := iadd (1629200103/2500000000) (8267246791/10000000000) (iadd (1136526309/312500000) (37453622947/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-946440553/5000000000) (-614845209/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-14311268619/10000000000) (-3451527311/2500000000) hM hI12 (by norm_num)
  have f3 := icmul (1891482963/2500000000) (2016402387/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (384761859/1000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5515646349/10000000000) := isub (384761859/1000000000) (5515646349/10000000000) (isub (5956614069/5000000000) (13081578201/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1629200103/2500000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (384761859/1000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (35/64) (71/128) (93/80) (4310651/16777216) (1629200103/2500000000) (384761859/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (369/320) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (838111/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (845345/1048576) := imul_nn (838111/1048576) (845345/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (411/512) (3617/1048576) (by norm_num) hx2
  have hc2 : (6922574143/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6972236257/10000000000) := cos_encl2 _ (411/512) (isub (6922574143/10000000000) (6972236257/10000000000) (imul_nn (6947384533/10000000000) (6947425867/10000000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-2481039/1000000000) (2481039/1000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7168577121/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7216549371/10000000000) := sin_encl2 _ (411/512) (iadd (7168577121/10000000000) (7216549371/10000000000) (imul_nn (143850837/200000000) (3596292321/5000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-23964729/10000000000) (23964729/10000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4687466013/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1186682751/2500000000) := imul_nn (4687466013/10000000000) (1186682751/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4854041419/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4913060513/10000000000) := imul_nn (4854041419/10000000000) (4913060513/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14687466013/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3686682751/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4854041419/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4913060513/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (1328345/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1328345/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2605/2048) (5415/1048576) (by norm_num) hx3
  have hc3 : (289456997/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (598663003/2000000000) := cos_encl2 _ (2605/2048) (isub (289456997/1000000000) (598663003/2000000000) (imul_nn (183995179/625000000) (2943962121/10000000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-24676447/5000000000) (24676447/5000000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4770752043/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1196504703/1250000000) := sin_encl2 _ (2605/2048) (iadd (4770752043/5000000000) (1196504703/1250000000) (imul_nn (4778353569/5000000000) (2389208643/2500000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-3800763/2500000000) (3800763/2500000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (390070631/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (813709463/5000000000) := imul_nn (390070631/2500000000) (813709463/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1285807757/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5204168323/10000000000) := imul_nn (1285807757/2500000000) (5204168323/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16247748537/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1637414993/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9997272447/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2529307209/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4 : (1676037/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1689851/1048576) := imul_nn (1676037/1048576) (1689851/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3287/2048) (6907/1048576) (by norm_num) hx4
  have hc4 : (-8152133/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-68983907/2500000000) := cos_encl2 _ (3287/2048) (isub (-8152133/200000000) (-68983907/2500000000) (imul_py (-341774847/10000000000) (-341767431/10000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-65831803/10000000000) (65831803/10000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497922423/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9996409073/10000000000) := sin_encl2 _ (3287/2048) (iadd (2497922423/2500000000) (9996409073/10000000000) (imul_nn (9993940973/10000000000) (312317431/312500000) pt91.2 hd4.1 (by norm_num)) (imul_nx (-2251281/10000000000) (2251281/10000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-188923627/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-63258501/5000000000) := imul_px (-188923627/10000000000) (-63258501/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2290604231/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4633285189/10000000000) := imul_nn (2290604231/5000000000) (4633285189/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1605882491/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (507738529/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14578480909/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (590020561/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (15201/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15201/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (477/256) (63/8192) (by norm_num) hx5
  have hc5 : (-1478481611/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2809601559/10000000000) := cos_encl2 _ (477/256) (isub (-1478481611/5000000000) (-2809601559/10000000000) (imul_py (-2883325023/10000000000) (-1441619879/5000000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-73638199/10000000000) (73638199/10000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (119410579/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4798738747/5000000000) := sin_encl2 _ (477/256) (iadd (119410579/125000000) (4798738747/5000000000) (imul_nn (9575020329/10000000000) (1915060697/2000000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-22174009/10000000000) (22174009/10000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1210977791/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-113625007/1000000000) := imul_px (-1210977791/10000000000) (-113625007/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (772666307/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3930495993/10000000000) := imul_nn (772666307/2000000000) (3930495993/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14847847119/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7555691429/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4610453111/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9340505009/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6 : (1083243/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1092245/524288) := imul_nn (1083243/524288) (1092245/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4249/2048) (4501/524288) (by norm_num) hx6
  have hc6 : (-4903717019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4753181641/10000000000) := cos_encl2 _ (4249/2048) (isub (-4903717019/10000000000) (-4753181641/10000000000) (imul_py (-4828538299/10000000000) (-4828360361/10000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-469867/62500000) (469867/62500000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2178808513/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8798462531/10000000000) := sin_encl2 _ (4249/2048) (iadd (2178808513/2500000000) (8798462531/10000000000) (imul_nn (8756686939/10000000000) (2189252411/2500000000) pt93.2 hd6.1 (by norm_num)) (imul_nx (-41452887/10000000000) (41452887/10000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-907537963/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-867449439/5000000000) := imul_px (-907537963/5000000000) (-867449439/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (636207531/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (814172059/2500000000) := imul_nn (636207531/2000000000) (814172059/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (13032771193/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (668824199/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21622850099/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10968849127/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (1176365/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1176365/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2307/1024) (4819/524288) (by norm_num) hx7
  have hc7 : (-6375851587/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6232890797/10000000000) := cos_encl2 _ (2307/1024) (isub (-6375851587/10000000000) (-6232890797/10000000000) (imul_py (-126090087/200000000) (-3152119017/5000000000) pt94.1 hd7.1 (by norm_num)) (imul_px (-71347237/10000000000) (71347237/10000000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019249/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1564048603/2000000000) := sin_encl2 _ (2307/1024) (iadd (7704019249/10000000000) (1564048603/2000000000) (imul_nn (485122949/625000000) (194057377/250000000) pt94.2 hd7.1 (by norm_num)) (imul_nx (-11589587/2000000000) (11589587/2000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-541642939/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1043017769/5000000000) := imul_px (-541642939/2500000000) (-1043017769/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2578395557/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2657388963/10000000000) := imul_nn (2578395557/10000000000) (2657388963/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10866199437/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5645224221/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3025155707/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24595087217/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1267505/524288) := imul_nn (1257167/524288) (1267505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4931/2048) (5169/524288) (by norm_num) hx8
  have hc8 : (-936482471/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7359435579/10000000000) := cos_encl2 _ (4931/2048) (isub (-936482471/1250000000) (-7359435579/10000000000) (imul_py (-475253/640000) (-3712733611/5000000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-66031643/10000000000) (66031643/10000000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3312002603/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770754457/10000000000) := sin_encl2 _ (4931/2048) (iadd (3312002603/5000000000) (6770754457/10000000000) (imul_nn (3348608539/5000000000) (1339508517/2000000000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-2287871/312500000) (2287871/312500000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2364052551/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2284842181/10000000000) := imul_px (-2364052551/10000000000) (-2284842181/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (257064661/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (267063517/1250000000) := imul_nn (257064661/1250000000) (267063517/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (4251073443/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9005606261/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (205138773/78125000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26731595353/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9 : (1328345/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339175/524288) := imul_nn (1328345/524288) (1339175/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2605/1024) (5415/524288) (by norm_num) hx9
  have hc9 : (-2081183657/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8208059271/10000000000) := cos_encl2 _ (2605/1024) (isub (-2081183657/2500000000) (-8208059271/10000000000) (imul_py (-129165897/156250000) (-8266176491/10000000000) pt96.1 hd9.1 (by norm_num)) (imul_px (-2905861/500000000) (2905861/500000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5541311621/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8925581/15625000) := sin_encl2 _ (2605/1024) (iadd (5541311621/10000000000) (8925581/15625000) (imul_nn (5626691667/10000000000) (2813495897/5000000000) pt96.2 hd9.1 (by norm_num)) (imul_nx (-42690023/5000000000) (42690023/5000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2460731493/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1192473729/5000000000) := imul_px (-2460731493/10000000000) (-1192473729/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1610092791/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1688535901/10000000000) := imul_nn (1610092791/10000000000) (1688535901/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6041415393/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6620658803/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5573571147/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14210065627/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806895/1048576) := imul_nn (2784145/1048576) (2806895/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1365/512) (11375/1048576) (by norm_num) hx10
  have hc10 : (-558747169/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2210023929/2500000000) := cos_encl2 _ (1365/512) (isub (-558747169/625000000) (-2210023929/2500000000) (imul_py (-8890286763/10000000000) (-8889763657/10000000000) pt97.1 hd10.1 (by norm_num)) (imul_px (-49667941/10000000000) (49667941/10000000000) pt97.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1120450887/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337478709/5000000000) := sin_encl2 _ (1365/512) (iadd (1120450887/2500000000) (2337478709/5000000000) (imul_nn (2289122891/5000000000) (286157199/625000000) pt97.2 hd10.1 (by norm_num)) (imul_nx (-48221117/5000000000) (48221117/5000000000) pt97.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2492574033/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-605196927/2500000000) := imul_px (-2492574033/10000000000) (-605196927/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1227305143/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (162929761/1250000000) := imul_nn (1227305143/10000000000) (162929761/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (44360517/125000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (839974219/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14547580439/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (14861784671/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11 : (2899389/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2923075/1048576) := imul_nn (2899389/1048576) (2923075/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2843/1024) (11843/1048576) (by norm_num) hx11
  have hc11 : (-4690385759/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1859899577/2000000000) := cos_encl2 _ (2843/1024) (isub (-4690385759/5000000000) (-1859899577/2000000000) (imul_py (-373617303/400000000) (-2334959207/2500000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-40338943/10000000000) (40338943/10000000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3465876929/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1838546621/5000000000) := sin_encl2 _ (2843/1024) (iadd (3465876929/10000000000) (1838546621/5000000000) (imul_nn (223210699/625000000) (3571598987/10000000000) pt98.2 hd11.1 (by norm_num)) (imul_nx (-21098851/2000000000) (21098851/2000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-620199289/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2413658949/10000000000) := imul_px (-620199289/2500000000) (-2413658949/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (56222423/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (972427741/10000000000) := imul_nn (56222423/625000000) (972427741/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (267011051/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (893106073/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (14997359823/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30695997083/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12 : (1502191/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1502191/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1473/512) (6161/524288) (by norm_num) hx12
  have hc12 : (-302581407/312500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620465541/10000000000) := cos_encl2 _ (1473/512) (isub (-302581407/312500000) (-9620465541/10000000000) (imul_py (-965186849/1000000000) (-386048083/400000000) pt99.1 hd12.1 (by norm_num)) (imul_px (-15368267/5000000000) (15368267/5000000000) pt99.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2502012237/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (341129303/1250000000) := sin_encl2 _ (1473/512) (iadd (2502012237/10000000000) (341129303/1250000000) (imul_nn (326929129/1250000000) (2615613629/10000000000) pt99.2 hd12.1 (by norm_num)) (imul_nx (-22684159/2000000000) (22684159/2000000000) pt99.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1219983869/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-19021571/80000000) := imul_px (-1219983869/5000000000) (-19021571/80000000) hp12 hc12 (by norm_num)
  have hi12 : (309185943/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (687702941/10000000000) := imul_nn (309185943/5000000000) (687702941/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-685961767/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-591484229/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7653272883/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3922962503/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13 : (775343/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (775343/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3041/1024) (3153/262144) (by norm_num) hx13
  have hc13 : (-4936621703/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1228923843/1250000000) := cos_encl2 _ (3041/1024) (isub (-4936621703/5000000000) (-1228923843/1250000000) (imul_py (-4926336707/5000000000) (-307873773/312500000) pt100.1 hd13.1 (by norm_num)) (imul_px (-2571249/1250000000) (2571249/1250000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (795791669/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828717843/10000000000) := sin_encl2 _ (3041/1024) (iadd (795791669/5000000000) (1828717843/10000000000) (imul_nn (1710088737/10000000000) (427553111/2500000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-118505399/10000000000) (118505399/10000000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-475992017/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1161426123/5000000000) := imul_px (-475992017/2000000000) (-1161426123/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (47005213/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (440815171/10000000000) := imul_nn (47005213/1250000000) (440815171/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3751883619/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-116573459/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7747283309/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6364903039/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (1275022207/10000000000) (66830427/400000000) hM hS13 (by norm_num)
  have e2 := imul_nn (17867172131/5000000000) (7399199783/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6187896221/2000000000) (-15098539599/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1517471341/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1058710049/1250000000) := iadd (1517471341/2500000000) (1058710049/1250000000) (iadd (37009366469/10000000000) (3866675959/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1090391177/2500000000) (-3360594247/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-14171854423/10000000000) (-1355774579/1000000000) hM hI13 (by norm_num)
  have f3 := icmul (611067769/1250000000) (5730597223/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3465583859/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (740339753/1250000000) := isub (3465583859/10000000000) (740339753/1250000000) (isub (4598090541/5000000000) (675703761/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1517471341/2500000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3465583859/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (71/128) (9/16) (93/80) (4044173/16777216) (1517471341/2500000000) (3465583859/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (183/160) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  rcases le_total t (369/320) with g1 | g1
  · 
    rcases le_total σ (71/128) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (71/128) with g3 | g3
    · 
      rcases le_total t (741/640) with g4 | g4
      · 
        exact bx2 σ t h1 g3 g1 g4
      · 
        exact bx3 σ t h1 g3 g4 h4
    · 
      exact bx4 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (35/64) ≤ s.re → s.re ≤ (9/16) → (183/160) ≤ |s.im| → |s.im| ≤ (93/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c72
end EM

#print axioms EM.RB_T120_c72.zeta_ne_zero_rect
