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

namespace RB_T120_c74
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

theorem logb52 : (395124371858047/100000000000000) ≤ Real.log (((52:ℕ)):ℝ) ∧ Real.log (((52:ℕ)):ℝ) ≤ (197562185929117/50000000000000) :=
  log_next 51 (by norm_num) 40 (3931825632723369/1000000000000000) (1965912816362619/500000000000000) (395124371858047/100000000000000) (197562185929117/50000000000000) logb51.1 logb51.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb53 : (992572978387791/250000000000000) ≤ Real.log (((53:ℕ)):ℝ) ∧ Real.log (((53:ℕ)):ℝ) ≤ (794058382710607/200000000000000) :=
  log_next 52 (by norm_num) 40 (395124371858047/100000000000000) (197562185929117/50000000000000) (992572978387791/250000000000000) (794058382710607/200000000000000) logb52.1 logb52.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((1373242671/2000000000) ≤ Real.cos (1667/2048) ∧ Real.cos (1667/2048) ≤ (1716553339/2500000000)) ∧ ((3635076139/5000000000) ≤ Real.sin (1667/2048) ∧ Real.sin (1667/2048) ≤ (7270152279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1385416711/5000000000) ≤ Real.cos (1321/1024) ∧ Real.cos (1321/1024) ≤ (2770833423/10000000000)) ∧ ((1921691777/2000000000) ≤ Real.sin (1321/1024) ∧ Real.sin (1321/1024) ≤ (4804229443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-35688927/625000000) ≤ Real.cos (1667/1024) ∧ Real.cos (1667/1024) ≤ (-571022831/10000000000)) ∧ ((4991841667/5000000000) ≤ Real.sin (1667/1024) ∧ Real.sin (1667/1024) ≤ (1996736667/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-626953473/2000000000) ≤ Real.cos (1935/1024) ∧ Real.cos (1935/1024) ≤ (-783691841/2500000000)) ∧ ((4747979401/5000000000) ≤ Real.sin (1935/1024) ∧ Real.sin (1935/1024) ≤ (9495958803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-5082982581/10000000000) ≤ Real.cos (4309/2048) ∧ Real.cos (4309/2048) ≤ (-254149129/500000000)) ∧ ((2152952741/2500000000) ≤ Real.sin (4309/2048) ∧ Real.sin (4309/2048) ≤ (1722362193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-51182341/78125000) ≤ Real.cos (585/256) ∧ Real.cos (585/256) ≤ (-6551339647/10000000000)) ∧ ((7555127319/10000000000) ≤ Real.sin (585/256) ∧ Real.sin (585/256) ≤ (188878183/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3825183137/5000000000) ≤ Real.cos (5001/2048) ∧ Real.cos (5001/2048) ≤ (-7650366273/10000000000)) ∧ ((6439867691/10000000000) ≤ Real.sin (5001/2048) ∧ Real.sin (5001/2048) ≤ (1609966923/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-846449643/1000000000) ≤ Real.cos (1321/512) ∧ Real.cos (1321/512) ≤ (-8464496429/10000000000)) ∧ ((5324687803/10000000000) ≤ Real.sin (1321/512) ∧ Real.sin (1321/512) ≤ (1331171951/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-9056104807/10000000000) ≤ Real.cos (5537/2048) ∧ Real.cos (5537/2048) ≤ (-4528052403/5000000000)) ∧ ((848220861/2000000000) ≤ Real.sin (5537/2048) ∧ Real.sin (5537/2048) ≤ (2120552153/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2368196851/2500000000) ≤ Real.cos (2883/1024) ∧ Real.cos (2883/1024) ≤ (-9472787403/10000000000)) ∧ ((3204106553/10000000000) ≤ Real.sin (2883/1024) ∧ Real.sin (2883/1024) ≤ (1602053277/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9751001999/10000000000) ≤ Real.cos (747/256) ∧ Real.cos (747/256) ≤ (-4875500999/5000000000)) ∧ ((1108823703/5000000000) ≤ Real.sin (747/256) ∧ Real.sin (747/256) ≤ (2217647407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9915782323/10000000000) ≤ Real.cos (771/256) ∧ Real.cos (771/256) ≤ (-4957891161/5000000000)) ∧ ((1295091091/10000000000) ≤ Real.sin (771/256) ∧ Real.sin (771/256) ≤ (323772773/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-124884671/125000000) ≤ Real.cos (3173/1024) ∧ Real.cos (3173/1024) ≤ (-9990773679/10000000000)) ∧ ((214733141/5000000000) ≤ Real.sin (3173/1024) ∧ Real.sin (3173/1024) ≤ (429466283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9992744791/10000000000) ≤ Real.cos (407/128) ∧ Real.cos (407/128) ≤ (-999274479/1000000000)) ∧ ((-380856331/10000000000) ≤ Real.sin (407/128) ∧ Real.sin (407/128) ≤ (-38085633/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4967393293/5000000000) ≤ Real.cos (1667/512) ∧ Real.cos (1667/512) ≤ (-1986957317/2000000000)) ∧ ((-45607289/400000000) ≤ Real.sin (1667/512) ∧ Real.sin (1667/512) ≤ (-71261389/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2457309579/2500000000) ≤ Real.cos (6813/2048) ∧ Real.cos (6813/2048) ≤ (-1965847663/2000000000)) ∧ ((-46003221/250000000) ≤ Real.sin (6813/2048) ∧ Real.sin (6813/2048) ≤ (-1840128839/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-15129739/15625000) ≤ Real.cos (6951/2048) ∧ Real.cos (6951/2048) ≤ (-9683032959/10000000000)) ∧ ((-49955471/200000000) ≤ Real.sin (6951/2048) ∧ Real.sin (6951/2048) ≤ (-2497773549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4752544043/5000000000) ≤ Real.cos (7081/2048) ∧ Real.cos (7081/2048) ≤ (-1901017617/2000000000)) ∧ ((-31069761/100000000) ≤ Real.sin (7081/2048) ∧ Real.sin (7081/2048) ≤ (-3106976099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9301462191/10000000000) ≤ Real.cos (1801/512) ∧ Real.cos (1801/512) ≤ (-930146219/1000000000)) ∧ ((-1835946699/5000000000) ≤ Real.sin (1801/512) ∧ Real.sin (1801/512) ≤ (-3671893397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1815326101/2000000000) ≤ Real.cos (7321/2048) ∧ Real.cos (7321/2048) ≤ (-1134578813/1250000000)) ∧ ((-1049249097/2500000000) ≤ Real.sin (7321/2048) ∧ Real.sin (7321/2048) ≤ (-4196996387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-1766730439/2000000000) ≤ Real.cos (7433/2048) ∧ Real.cos (7433/2048) ≤ (-4416826097/5000000000)) ∧ ((-1171713193/2500000000) ≤ Real.sin (7433/2048) ∧ Real.sin (7433/2048) ≤ (-4686852771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4288420083/5000000000) ≤ Real.cos (1885/512) ∧ Real.cos (1885/512) ≤ (-1715368033/2000000000)) ∧ ((-2570885683/5000000000) ≤ Real.sin (1885/512) ∧ Real.sin (1885/512) ≤ (-1028354273/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-166150189/200000000) ≤ Real.cos (7643/2048) ∧ Real.cos (7643/2048) ≤ (-8307509449/10000000000)) ∧ ((-5566442917/10000000000) ≤ Real.sin (7643/2048) ∧ Real.sin (7643/2048) ≤ (-1391610729/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-8031738763/10000000000) ≤ Real.cos (7741/2048) ∧ Real.cos (7741/2048) ≤ (-4015869381/5000000000)) ∧ ((-5957446807/10000000000) ≤ Real.sin (7741/2048) ∧ Real.sin (7741/2048) ≤ (-2978723403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-7749938647/10000000000) ≤ Real.cos (7835/2048) ∧ Real.cos (7835/2048) ≤ (-3874969323/5000000000)) ∧ ((-631968757/1000000000) ≤ Real.sin (7835/2048) ∧ Real.sin (7835/2048) ≤ (-6319687569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-466348459/625000000) ≤ Real.cos (3963/1024) ∧ Real.cos (3963/1024) ≤ (-7461575343/10000000000)) ∧ ((-66576943/100000000) ≤ Real.sin (3963/1024) ∧ Real.sin (3963/1024) ≤ (-6657694299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1434421379/2000000000) ≤ Real.cos (8013/2048) ∧ Real.cos (8013/2048) ≤ (-3586053447/5000000000)) ∧ ((-6968563891/10000000000) ≤ Real.sin (8013/2048) ∧ Real.sin (8013/2048) ≤ (-696856389/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-6876790943/10000000000) ≤ Real.cos (4049/1024) ∧ Real.cos (4049/1024) ≤ (-3438395471/5000000000)) ∧ ((-3630073909/5000000000) ≤ Real.sin (4049/1024) ∧ Real.sin (4049/1024) ≤ (-7260147817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-3292171711/5000000000) ≤ Real.cos (8179/2048) ∧ Real.cos (8179/2048) ≤ (-6584343421/10000000000)) ∧ ((-3763190857/5000000000) ≤ Real.sin (8179/2048) ∧ Real.sin (8179/2048) ≤ (-7526381713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-251567723/400000000) ≤ Real.cos (4129/1024) ∧ Real.cos (4129/1024) ≤ (-3144596537/5000000000)) ∧ ((-7774705813/10000000000) ≤ Real.sin (4129/1024) ∧ Real.sin (4129/1024) ≤ (-1943676453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-5996414871/10000000000) ≤ Real.cos (4167/1024) ∧ Real.cos (4167/1024) ≤ (-599641487/1000000000)) ∧ ((-8002687593/10000000000) ≤ Real.sin (4167/1024) ∧ Real.sin (4167/1024) ≤ (-1000335949/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-5703404203/10000000000) ≤ Real.cos (1051/256) ∧ Real.cos (1051/256) ≤ (-2851702101/5000000000)) ∧ ((-8214084277/10000000000) ≤ Real.sin (1051/256) ∧ Real.sin (1051/256) ≤ (-2053521069/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-5411163053/10000000000) ≤ Real.cos (265/64) ∧ Real.cos (265/64) ≤ (-1352790763/2500000000)) ∧ ((-1681895531/2000000000) ≤ Real.sin (265/64) ∧ Real.sin (265/64) ≤ (-4204738827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-2560312603/5000000000) ≤ Real.cos (4275/1024) ∧ Real.cos (4275/1024) ≤ (-1024125041/2000000000)) ∧ ((-1717896359/2000000000) ≤ Real.sin (4275/1024) ∧ Real.sin (4275/1024) ≤ (-4294740897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-4832657617/10000000000) ≤ Real.cos (4309/1024) ∧ Real.cos (4309/1024) ≤ (-302041101/625000000)) ∧ ((-350189481/400000000) ≤ Real.sin (4309/1024) ∧ Real.sin (4309/1024) ≤ (-68396383/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-2274031053/5000000000) ≤ Real.cos (2171/512) ∧ Real.cos (2171/512) ≤ (-909612421/2000000000)) ∧ ((-8905904283/10000000000) ≤ Real.sin (2171/512) ∧ Real.sin (2171/512) ≤ (-4452952141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (129/256) 129 256 (679881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (172385/1048576) :=
  rpow_hi 37 (by norm_num) (1/2) 128 256 (172385/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-213378867/500000000) ≤ Real.cos (2187/512) ∧ Real.cos (2187/512) ≤ (-4267577339/10000000000)) ∧ ((-452182993/500000000) ≤ Real.sin (2187/512) ∧ Real.sin (2187/512) ≤ (-9043659859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (129/256) 129 256 (1341611/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1360813/8388608) :=
  rpow_hi 38 (by norm_num) (1/2) 128 256 (1360813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-1995940529/5000000000) ≤ Real.cos (4405/1024) ∧ Real.cos (4405/1024) ≤ (-3991881057/10000000000)) ∧ ((-2292172627/2500000000) ≤ Real.sin (4405/1024) ∧ Real.sin (4405/1024) ≤ (-9168690507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (129/256) 129 256 (1324165/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2686507/16777216) :=
  rpow_hi 39 (by norm_num) (1/2) 128 256 (2686507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-3717059977/10000000000) ≤ Real.cos (8871/2048) ∧ Real.cos (8871/2048) ≤ (-464632497/1250000000)) ∧ ((-9283505003/10000000000) ≤ Real.sin (8871/2048) ∧ Real.sin (8871/2048) ≤ (-4641752501/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (129/256) 129 256 (1307379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2652713/16777216) :=
  rpow_hi 40 (by norm_num) (1/2) 128 256 (2652713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-3448109893/10000000000) ≤ Real.cos (4465/1024) ∧ Real.cos (4465/1024) ≤ (-862027473/2500000000)) ∧ ((-293335043/312500000) ≤ Real.sin (4465/1024) ∧ Real.sin (4465/1024) ≤ (-75093771/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (129/256) 129 256 (322803/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2620163/16777216) :=
  rpow_hi 41 (by norm_num) (1/2) 128 256 (2620163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-25447423/80000000) ≤ Real.cos (2247/512) ∧ Real.cos (2247/512) ≤ (-1590463937/5000000000)) ∧ ((-474029793/500000000) ≤ Real.sin (2247/512) ∧ Real.sin (2247/512) ≤ (-9480595859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (129/256) 129 256 (318907/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2588783/16777216) :=
  rpow_hi 42 (by norm_num) (1/2) 128 256 (2588783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-291586577/1000000000) ≤ Real.cos (9045/2048) ∧ Real.cos (9045/2048) ≤ (-2915865769/10000000000)) ∧ ((-9565444413/10000000000) ≤ Real.sin (9045/2048) ∧ Real.sin (9045/2048) ≤ (-2391361103/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 43 (by norm_num) (129/256) 129 256 (78787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((43:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (319813/2097152) :=
  rpow_hi 43 (by norm_num) (1/2) 128 256 (319813/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-664490183/2500000000) ≤ Real.cos (2275/512) ∧ Real.cos (2275/512) ≤ (-2657960731/10000000000)) ∧ ((-4820146387/5000000000) ≤ Real.sin (2275/512) ∧ Real.sin (2275/512) ≤ (-9640292773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 44 (by norm_num) (129/256) 129 256 (2492145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((44:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2529263/16777216) :=
  rpow_hi 44 (by norm_num) (1/2) 128 256 (2529263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-480575777/2000000000) ≤ Real.cos (4577/1024) ∧ Real.cos (4577/1024) ≤ (-600719721/2500000000)) ∧ ((-9707016693/10000000000) ≤ Real.sin (4577/1024) ∧ Real.sin (4577/1024) ≤ (-2426754173/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 45 (by norm_num) (129/256) 129 256 (2464083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((45:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1250501/8388608) :=
  rpow_hi 45 (by norm_num) (1/2) 128 256 (1250501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-2150895369/10000000000) ≤ Real.cos (9207/2048) ∧ Real.cos (9207/2048) ≤ (-268861921/1250000000)) ∧ ((-976594333/1000000000) ≤ Real.sin (9207/2048) ∧ Real.sin (9207/2048) ≤ (-9765943329/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 46 (by norm_num) (129/256) 129 256 (2436943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((46:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (618417/4194304) :=
  rpow_hi 46 (by norm_num) (1/2) 128 256 (618417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-47556633/250000000) ≤ Real.cos (9259/2048) ∧ Real.cos (9259/2048) ≤ (-1902265319/10000000000)) ∧ ((-2454350559/2500000000) ≤ Real.sin (9259/2048) ∧ Real.sin (9259/2048) ≤ (-1963480447/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 47 (by norm_num) (129/256) 129 256 (602669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((47:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2447211/16777216) :=
  rpow_hi 47 (by norm_num) (1/2) 128 256 (2447211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-831019783/5000000000) ≤ Real.cos (9309/2048) ∧ Real.cos (9309/2048) ≤ (-332407913/2000000000)) ∧ ((-9860913979/10000000000) ≤ Real.sin (9309/2048) ∧ Real.sin (9309/2048) ≤ (-4930456989/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 48 (by norm_num) (129/256) 129 256 (2385237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((48:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2421585/16777216) :=
  rpow_hi 48 (by norm_num) (1/2) 128 256 (2421585/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-1420823209/10000000000) ≤ Real.cos (9359/2048) ∧ Real.cos (9359/2048) ≤ (-177602901/1250000000)) ∧ ((-197970969/200000000) ≤ Real.sin (9359/2048) ∧ Real.sin (9359/2048) ≤ (-9898548449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 49 (by norm_num) (129/256) 129 256 (1180291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((49:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (599187/4194304) :=
  rpow_hi 49 (by norm_num) (1/2) 128 256 (599187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-1183608649/10000000000) ≤ Real.cos (147/32) ∧ Real.cos (147/32) ≤ (-147951081/1250000000)) ∧ ((-992970647/1000000000) ≤ Real.sin (147/32) ∧ Real.sin (147/32) ≤ (-9929706469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 50 (by norm_num) (129/256) 129 256 (73021/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((50:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2372659/16777216) :=
  rpow_hi 50 (by norm_num) (1/2) 128 256 (2372659/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-38217519/400000000) ≤ Real.cos (9455/2048) ∧ Real.cos (9455/2048) ≤ (-477718987/5000000000)) ∧ ((-622140767/625000000) ≤ Real.sin (9455/2048) ∧ Real.sin (9455/2048) ≤ (-9954252271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 51 (by norm_num) (129/256) 129 256 (2313471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((51:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2349283/16777216) :=
  rpow_hi 51 (by norm_num) (1/2) 128 256 (2349283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-363382063/5000000000) ≤ Real.cos (4751/1024) ∧ Real.cos (4751/1024) ≤ (-5814113/80000000)) ∧ ((-9973555731/10000000000) ≤ Real.sin (4751/1024) ∧ Real.sin (4751/1024) ≤ (-997355573/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 52 (by norm_num) (129/256) 129 256 (2290945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((52:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (290823/2097152) :=
  rpow_hi 52 (by norm_num) (1/2) 128 256 (290823/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-502584233/10000000000) ≤ Real.cos (2387/512) ∧ Real.cos (2387/512) ≤ (-62823029/1250000000)) ∧ ((-998736247/1000000000) ≤ Real.sin (2387/512) ∧ Real.sin (2387/512) ≤ (-9987362469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (567265/4194304) ≤ (((53:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 53 (by norm_num) (129/256) 129 256 (567265/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((53:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1152265/8388608) :=
  rpow_hi 53 (by norm_num) (1/2) 128 256 (1152265/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 130 256 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((29:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3074743/16777216) :=
  rpow_hi 29 (by norm_num) (129/256) 129 256 (3074743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (65/128) 130 256 (745691/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((30:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1511331/8388608) :=
  rpow_hi 30 (by norm_num) (129/256) 129 256 (1511331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (65/128) 130 256 (2933509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((31:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2973129/16777216) :=
  rpow_hi 31 (by norm_num) (129/256) 129 256 (2973129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (65/128) 130 256 (2886593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((32:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1462971/8388608) :=
  rpow_hi 32 (by norm_num) (129/256) 129 256 (1462971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (65/128) 130 256 (2841837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((33:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2880923/16777216) :=
  rpow_hi 33 (by norm_num) (129/256) 129 256 (2880923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (65/128) 130 256 (349885/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((34:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2837909/16777216) :=
  rpow_hi 34 (by norm_num) (129/256) 129 256 (2837909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (65/128) 130 256 (2758179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((35:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2796757/16777216) :=
  rpow_hi 35 (by norm_num) (129/256) 129 256 (2796757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (65/128) 130 256 (2719003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((36:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (344667/2097152) :=
  rpow_hi 36 (by norm_num) (129/256) 129 256 (344667/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (65/128) 130 256 (1340717/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((37:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2719529/16777216) :=
  rpow_hi 37 (by norm_num) (129/256) 129 256 (2719529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (65/128) 130 256 (2645365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((38:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2683227/16777216) :=
  rpow_hi 38 (by norm_num) (129/256) 129 256 (2683227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (65/128) 130 256 (652675/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((39:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2648335/16777216) :=
  rpow_hi 39 (by norm_num) (129/256) 129 256 (2648335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 40 (by norm_num) (65/128) 130 256 (1288675/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((40:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2614763/16777216) :=
  rpow_hi 40 (by norm_num) (129/256) 129 256 (2614763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 41 (by norm_num) (65/128) 130 256 (1272617/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((41:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2582429/16777216) :=
  rpow_hi 41 (by norm_num) (129/256) 129 256 (2582429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 42 (by norm_num) (65/128) 130 256 (2514277/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((42:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2551261/16777216) :=
  rpow_hi 42 (by norm_num) (129/256) 129 256 (2551261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 43 (by norm_num) (65/128) 130 256 (2484413/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((43:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2521189/16777216) :=
  rpow_hi 43 (by norm_num) (129/256) 129 256 (2521189/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 44 (by norm_num) (65/128) 130 256 (2455577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((44:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1246075/8388608) :=
  rpow_hi 44 (by norm_num) (129/256) 129 256 (1246075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 45 (by norm_num) (65/128) 130 256 (1213857/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((45:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (308011/2097152) :=
  rpow_hi 45 (by norm_num) (129/256) 129 256 (308011/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 46 (by norm_num) (65/128) 130 256 (4689/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((46:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (609237/4194304) :=
  rpow_hi 46 (by norm_num) (129/256) 129 256 (609237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt246 : ((6841324143/10000000000) ≤ Real.cos (837/1024) ∧ Real.cos (837/1024) ≤ (427582759/625000000)) ∧ ((1823394567/2500000000) ≤ Real.sin (837/1024) ∧ Real.sin (837/1024) ≤ (7293578269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((1361942137/5000000000) ≤ Real.cos (663/512) ∧ Real.cos (663/512) ≤ (108955371/400000000)) ∧ ((9621873749/10000000000) ≤ Real.sin (663/512) ∧ Real.sin (663/512) ≤ (7697499/8000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-158595973/2500000000) ≤ Real.cos (3347/2048) ∧ Real.cos (3347/2048) ≤ (-634383891/10000000000)) ∧ ((311870549/312500000) ≤ Real.sin (3347/2048) ∧ Real.sin (3347/2048) ≤ (9979857569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-3208858123/10000000000) ≤ Real.cos (1943/1024) ∧ Real.cos (1943/1024) ≤ (-1604429061/5000000000)) ∧ ((9471178889/10000000000) ≤ Real.sin (1943/1024) ∧ Real.sin (1943/1024) ≤ (947117889/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-1288572851/2500000000) ≤ Real.cos (2163/1024) ∧ Real.cos (2163/1024) ≤ (-5154291403/10000000000)) ∧ ((4284661017/5000000000) ≤ Real.sin (2163/1024) ∧ Real.sin (2163/1024) ≤ (1713864407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-6617488243/10000000000) ≤ Real.cos (2349/1024) ∧ Real.cos (2349/1024) ≤ (-3308744121/5000000000)) ∧ ((7497256121/10000000000) ≤ Real.sin (2349/1024) ∧ Real.sin (2349/1024) ≤ (3748628061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-1928222453/2500000000) ≤ Real.cos (5021/2048) ∧ Real.cos (5021/2048) ≤ (-7712889811/10000000000)) ∧ ((1591212799/2500000000) ≤ Real.sin (5021/2048) ∧ Real.sin (5021/2048) ≤ (6364851197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-8518649337/10000000000) ≤ Real.cos (5305/2048) ∧ Real.cos (5305/2048) ≤ (-1064831167/1250000000)) ∧ ((5237615247/10000000000) ≤ Real.sin (5305/2048) ∧ Real.sin (5305/2048) ≤ (327350953/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-9101140161/10000000000) ≤ Real.cos (5559/2048) ∧ Real.cos (5559/2048) ≤ (-28441063/31250000)) ∧ ((2071789551/5000000000) ≤ Real.sin (5559/2048) ∧ Real.sin (5559/2048) ≤ (4143579103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-4754086451/5000000000) ≤ Real.cos (5789/2048) ∧ Real.cos (5789/2048) ≤ (-9508172901/10000000000)) ∧ ((774380723/2500000000) ≤ Real.sin (5789/2048) ∧ Real.sin (5789/2048) ≤ (3097522893/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-122203999/125000000) ≤ Real.cos (375/128) ∧ Real.cos (375/128) ≤ (-9776319919/10000000000)) ∧ ((420645639/2000000000) ≤ Real.sin (375/128) ∧ Real.sin (375/128) ≤ (525807049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-9930852373/10000000000) ≤ Real.cos (6193/2048) ∧ Real.cos (6193/2048) ≤ (-2482713093/2500000000)) ∧ ((586977671/5000000000) ≤ Real.sin (6193/2048) ∧ Real.sin (6193/2048) ≤ (1173955343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-4997710321/5000000000) ≤ Real.cos (1593/512) ∧ Real.cos (1593/512) ≤ (-9995420641/10000000000)) ∧ ((302599087/10000000000) ≤ Real.sin (1593/512) ∧ Real.sin (1593/512) ≤ (18912443/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-1239938927/1250000000) ≤ Real.cos (3347/1024) ∧ Real.cos (3347/1024) ≤ (-1983902283/2000000000)) ∧ ((-1266212177/10000000000) ≤ Real.sin (3347/1024) ∧ Real.sin (3347/1024) ≤ (-79138261/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-9803162461/10000000000) ≤ Real.cos (6841/2048) ∧ Real.cos (6841/2048) ≤ (-490158123/500000000)) ∧ ((-394867359/2000000000) ≤ Real.sin (6841/2048) ∧ Real.sin (6841/2048) ≤ (-987168397/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-9647979813/10000000000) ≤ Real.cos (6979/2048) ∧ Real.cos (6979/2048) ≤ (-2411994953/2500000000)) ∧ ((-657480301/2500000000) ≤ Real.sin (6979/2048) ∧ Real.sin (6979/2048) ≤ (-2629921203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-1182715361/1250000000) ≤ Real.cos (7109/2048) ∧ Real.cos (7109/2048) ≤ (-9461722887/10000000000)) ∧ ((-1618317027/5000000000) ≤ Real.sin (7109/2048) ∧ Real.sin (7109/2048) ≤ (-3236634053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-4624268421/5000000000) ≤ Real.cos (7233/2048) ∧ Real.cos (7233/2048) ≤ (-9248536841/10000000000)) ∧ ((-760646207/2000000000) ≤ Real.sin (7233/2048) ∧ Real.sin (7233/2048) ≤ (-1901615517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-1802835893/2000000000) ≤ Real.cos (7351/2048) ∧ Real.cos (7351/2048) ≤ (-1126772433/1250000000)) ∧ ((-4329499807/10000000000) ≤ Real.sin (7351/2048) ∧ Real.sin (7351/2048) ≤ (-2164749903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-8764051849/10000000000) ≤ Real.cos (7463/2048) ∧ Real.cos (7463/2048) ≤ (-1095506481/1250000000)) ∧ ((-4815744511/10000000000) ≤ Real.sin (7463/2048) ∧ Real.sin (7463/2048) ≤ (-481574451/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-2125150941/2500000000) ≤ Real.cos (3785/1024) ∧ Real.cos (3785/1024) ≤ (-8500603763/10000000000)) ∧ ((-2633426269/5000000000) ≤ Real.sin (3785/1024) ∧ Real.sin (3785/1024) ≤ (-5266852537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-514067587/625000000) ≤ Real.cos (7673/2048) ∧ Real.cos (7673/2048) ≤ (-8225081391/10000000000)) ∧ ((-2843766697/5000000000) ≤ Real.sin (7673/2048) ∧ Real.sin (7673/2048) ≤ (-5687533393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-794064591/1000000000) ≤ Real.cos (1943/512) ∧ Real.cos (1943/512) ≤ (-7940645909/10000000000)) ∧ ((-6078333863/10000000000) ≤ Real.sin (1943/512) ∧ Real.sin (1943/512) ≤ (-3039166931/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-153067903/200000000) ≤ Real.cos (3933/1024) ∧ Real.cos (3933/1024) ≤ (-7653395149/10000000000)) ∧ ((-3218133881/5000000000) ≤ Real.sin (3933/1024) ∧ Real.sin (3933/1024) ≤ (-6436267761/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((-1839987191/2500000000) ≤ Real.cos (7957/2048) ∧ Real.cos (7957/2048) ≤ (-7359948763/10000000000)) ∧ ((-6769871063/10000000000) ≤ Real.sin (7957/2048) ∧ Real.sin (7957/2048) ≤ (-3384935531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-3381258157/5000000000) ≤ Real.cos (4065/1024) ∧ Real.cos (4065/1024) ≤ (-6762516313/10000000000)) ∧ ((-3683353537/5000000000) ≤ Real.sin (4065/1024) ∧ Real.sin (4065/1024) ≤ (-7366707073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-6462219211/10000000000) ≤ Real.cos (2053/512) ∧ Real.cos (2053/512) ≤ (-646221921/1000000000)) ∧ ((-1526299091/2000000000) ≤ Real.sin (2053/512) ∧ Real.sin (2053/512) ≤ (-3815747727/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-1540776509/2500000000) ≤ Real.cos (8291/2048) ∧ Real.cos (8291/2048) ≤ (-1232621207/2000000000)) ∧ ((-7875031683/10000000000) ≤ Real.sin (8291/2048) ∧ Real.sin (8291/2048) ≤ (-3937515841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-5862737533/10000000000) ≤ Real.cos (523/128) ∧ Real.cos (523/128) ≤ (-1465684383/2500000000)) ∧ ((-2025282521/2500000000) ≤ Real.sin (523/128) ∧ Real.sin (523/128) ≤ (-8101130083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-173945559/312500000) ≤ Real.cos (4221/1024) ∧ Real.cos (4221/1024) ≤ (-5566257887/10000000000)) ∧ ((-4153816713/5000000000) ≤ Real.sin (4221/1024) ∧ Real.sin (4221/1024) ≤ (-332305337/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-5270813323/10000000000) ≤ Real.cos (4257/1024) ∧ Real.cos (4257/1024) ≤ (-2635406661/5000000000)) ∧ ((-8498148441/10000000000) ≤ Real.sin (4257/1024) ∧ Real.sin (4257/1024) ≤ (-212453711/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-4977327301/10000000000) ≤ Real.cos (1073/256) ∧ Real.cos (1073/256) ≤ (-49773273/100000000)) ∧ ((-1734660923/2000000000) ≤ Real.sin (1073/256) ∧ Real.sin (1073/256) ≤ (-4336652307/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-2343328013/5000000000) ≤ Real.cos (2163/512) ∧ Real.cos (2163/512) ≤ (-187466241/400000000)) ∧ ((-441687829/500000000) ≤ Real.sin (2163/512) ∧ Real.sin (2163/512) ≤ (-8833756579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-879918047/2000000000) ≤ Real.cos (4359/1024) ∧ Real.cos (4359/1024) ≤ (-2199795117/5000000000)) ∧ ((-4490089247/5000000000) ≤ Real.sin (4359/1024) ∧ Real.sin (4359/1024) ≤ (-8980178493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-128512717/312500000) ≤ Real.cos (8783/2048) ∧ Real.cos (8783/2048) ≤ (-4112406943/10000000000)) ∧ ((-4557633957/5000000000) ≤ Real.sin (8783/2048) ∧ Real.sin (8783/2048) ≤ (-9115267913/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-3834614271/10000000000) ≤ Real.cos (8845/2048) ∧ Real.cos (8845/2048) ≤ (-383461427/1000000000)) ∧ ((-9235568927/10000000000) ≤ Real.sin (8845/2048) ∧ Real.sin (8845/2048) ≤ (-4617784463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-444733907/1250000000) ≤ Real.cos (4453/1024) ∧ Real.cos (4453/1024) ≤ (-711574251/2000000000)) ∧ ((-1869134047/2000000000) ≤ Real.sin (4453/1024) ∧ Real.sin (4453/1024) ≤ (-4672835117/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-131303389/400000000) ≤ Real.cos (4483/1024) ∧ Real.cos (4483/1024) ≤ (-820646181/2500000000)) ∧ ((-4722939697/5000000000) ≤ Real.sin (4483/1024) ∧ Real.sin (4483/1024) ≤ (-9445879393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((-753448483/2500000000) ≤ Real.cos (141/32) ∧ Real.cos (141/32) ≤ (-3013793931/10000000000)) ∧ ((-476752153/500000000) ≤ Real.sin (141/32) ∧ Real.sin (141/32) ≤ (-9535043059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((-2483371/10000000) ≤ Real.cos (9137/2048) ∧ Real.cos (9137/2048) ≤ (-2483370999/10000000000)) ∧ ((-9686736731/10000000000) ≤ Real.sin (9137/2048) ∧ Real.sin (9137/2048) ≤ (-968673673/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((-445425077/2000000000) ≤ Real.cos (9191/2048) ∧ Real.cos (9191/2048) ≤ (-278390673/1250000000)) ∧ ((-9748841599/10000000000) ≤ Real.sin (9191/2048) ∧ Real.sin (9191/2048) ≤ (-4874420799/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-246764807/1250000000) ≤ Real.cos (2311/512) ∧ Real.cos (2311/512) ≤ (-394823691/2000000000)) ∧ ((-9803206431/10000000000) ≤ Real.sin (2311/512) ∧ Real.sin (2311/512) ≤ (-980320643/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-862299677/5000000000) ≤ Real.cos (581/128) ∧ Real.cos (581/128) ≤ (-1724599353/10000000000)) ∧ ((-9850165333/10000000000) ≤ Real.sin (581/128) ∧ Real.sin (581/128) ≤ (-2462541333/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-295759559/2000000000) ≤ Real.cos (9347/2048) ∧ Real.cos (9347/2048) ≤ (-739398897/5000000000)) ∧ ((-4945026721/5000000000) ≤ Real.sin (9347/2048) ∧ Real.sin (9347/2048) ≤ (-9890053441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((-77610617/625000000) ≤ Real.cos (2349/512) ∧ Real.cos (2349/512) ≤ (-1241769871/10000000000)) ∧ ((-620162553/625000000) ≤ Real.sin (2349/512) ∧ Real.sin (2349/512) ≤ (-9922600847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((-1004031139/10000000000) ≤ Real.cos (9445/2048) ∧ Real.cos (9445/2048) ≤ (-502015569/5000000000)) ∧ ((-4974734201/5000000000) ≤ Real.sin (9445/2048) ∧ Real.sin (9445/2048) ≤ (-9949468401/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((-77058607/1000000000) ≤ Real.cos (9493/2048) ∧ Real.cos (9493/2048) ≤ (-770586069/10000000000)) ∧ ((-9970265649/10000000000) ≤ Real.sin (9493/2048) ∧ Real.sin (9493/2048) ≤ (-623141603/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((-270796717/5000000000) ≤ Real.cos (2385/512) ∧ Real.cos (2385/512) ≤ (-541593433/10000000000)) ∧ ((-9985323057/10000000000) ≤ Real.sin (2385/512) ∧ Real.sin (2385/512) ≤ (-624082691/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((-63439193/2000000000) ≤ Real.cos (4793/1024) ∧ Real.cos (4793/1024) ≤ (-79298991/2500000000)) ∧ ((-999496807/1000000000) ≤ Real.sin (4793/1024) ∧ Real.sin (4793/1024) ≤ (-9994968069/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp298 : (593673/4194304) ≤ (((47:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 47 (by norm_num) (65/128) 130 256 (593673/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((47:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2410681/16777216) :=
  rpow_hi 47 (by norm_num) (129/256) 129 256 (2410681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (131/256) 131 256 (2943397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (((30:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2982769/16777216) :=
  rpow_hi 30 (by norm_num) (65/128) 130 256 (2982769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (131/256) 131 256 (1447211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (((31:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1466757/8388608) :=
  rpow_hi 31 (by norm_num) (65/128) 130 256 (1466757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (131/256) 131 256 (2847777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (((32:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1443299/8388608) :=
  rpow_hi 32 (by norm_num) (65/128) 130 256 (1443299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (131/256) 131 256 (1401643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (((33:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1420921/8388608) :=
  rpow_hi 33 (by norm_num) (65/128) 130 256 (1420921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (131/256) 131 256 (690197/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (((34:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2799085/16777216) :=
  rpow_hi 34 (by norm_num) (65/128) 130 256 (2799085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (131/256) 131 256 (1360069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (((35:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (344773/2097152) :=
  rpow_hi 35 (by norm_num) (65/128) 130 256 (344773/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (131/256) 131 256 (2681207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (((36:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (84969/524288) :=
  rpow_hi 36 (by norm_num) (65/128) 130 256 (84969/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (131/256) 131 256 (2643877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (((37:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2681439/16777216) :=
  rpow_hi 37 (by norm_num) (65/128) 130 256 (2681439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (131/256) 131 256 (1304021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (((38:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1322685/8388608) :=
  rpow_hi 38 (by norm_num) (65/128) 130 256 (1322685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (131/256) 131 256 (2573605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (((39:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2610705/16777216) :=
  rpow_hi 39 (by norm_num) (65/128) 130 256 (2610705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (131/256) 131 256 (2540477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (((40:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2577355/16777216) :=
  rpow_hi 40 (by norm_num) (65/128) 130 256 (2577355/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp388 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp389 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp390 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp391 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp392 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp393 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp394 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp395 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp396 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp397 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp398 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp399 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp400 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp401 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp402 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp403 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp404 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp405 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp406 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp407 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp408 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp409 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp410 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp411 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp412 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp413 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp414 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp415 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp416 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp417 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp418 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp419 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp420 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp421 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp422 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp423 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp424 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp425 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp426 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp427 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp428 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp429 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp430 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp431 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp432 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (33/64) 132 256 (2955769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp433 : (((29:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1497455/8388608) :=
  rpow_hi 29 (by norm_num) (131/256) 131 256 (1497455/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp434 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (33/64) 132 256 (1452275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp435 : (((30:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1471701/8388608) :=
  rpow_hi 30 (by norm_num) (131/256) 131 256 (1471701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp436 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (33/64) 132 256 (2855855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp437 : (((31:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894427/16777216) :=
  rpow_hi 31 (by norm_num) (131/256) 131 256 (2894427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp438 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 32 (by norm_num) (33/64) 132 256 (702371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp439 : (((32:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1423891/8388608) :=
  rpow_hi 32 (by norm_num) (131/256) 131 256 (1423891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp440 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 33 (by norm_num) (33/64) 132 256 (2765259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp441 : (((33:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2803291/16777216) :=
  rpow_hi 33 (by norm_num) (131/256) 131 256 (2803291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp442 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 34 (by norm_num) (33/64) 132 256 (2723019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp443 : (((34:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2760793/16777216) :=
  rpow_hi 34 (by norm_num) (131/256) 131 256 (2760793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp444 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 35 (by norm_num) (33/64) 132 256 (1341311/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp445 : (((35:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2720143/16777216) :=
  rpow_hi 35 (by norm_num) (131/256) 131 256 (2720143/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp446 : (2508579/16777216) ≤ (((41:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (131/256) 131 256 (2508579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp447 : (((41:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2545239/16777216) :=
  rpow_hi 41 (by norm_num) (65/128) 130 256 (2545239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp448 : (82623/524288) ≤ (((36:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 36 (by norm_num) (33/64) 132 256 (82623/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp449 : (((36:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (670303/4194304) :=
  rpow_hi 36 (by norm_num) (131/256) 131 256 (670303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨53, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2416690173/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (303987519/625000000) := imul_nn (2416690173/5000000000) (303987519/625000000) hp2 hc2 (by norm_num)
  have hi2 : (5118714989/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (643618443/1250000000) := imul_nn (5118714989/10000000000) (643618443/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7416690173/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (928987519/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5118714989/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (643618443/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (789251979/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (807092421/5000000000) := imul_nn (789251979/5000000000) (807092421/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5519523257/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5551612921/10000000000) := imul_nn (5519523257/10000000000) (5551612921/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1025742769/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8238992573/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5319119123/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2140112093/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-37789547/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-267253663/10000000000) := imul_px (-37789547/1250000000) (-267253663/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4963897139/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (624100503/1250000000) := imul_nn (4963897139/10000000000) (624100503/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2013695991/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16210731483/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3120427077/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15693364489/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-709357271/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-10753243/78125000) := imul_px (-709357271/5000000000) (-10753243/78125000) hp5 hc5 (by norm_num)
  have hi5 : (2107280091/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2126135301/5000000000) := imul_nn (2107280091/5000000000) (2126135301/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7345426693/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14834316379/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19816695567/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19945635091/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-261273439/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2045663263/10000000000) := imul_px (-261273439/1250000000) (-2045663263/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3482371047/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3524651833/10000000000) := imul_nn (3482371047/10000000000) (3524651833/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6300332937/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3197163279/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11649533307/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5867571731/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1244930901/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2443810257/10000000000) := imul_px (-1244930901/5000000000) (-2443810257/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (564426731/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1433719757/5000000000) := imul_nn (564426731/2000000000) (1433719757/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1263850509/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10344842859/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26121200269/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13168863219/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2716311391/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-20871029/78125000) := imul_px (-2716311391/10000000000) (-20871029/78125000) hp8 hc8 (by norm_num)
  have hi8 : (112242001/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2290496493/10000000000) := imul_nn (112242001/500000000) (2290496493/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7394492681/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7673351147/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28366040289/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28628222931/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2830740461/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2788185209/10000000000) := imul_px (-2830740461/10000000000) (-2788185209/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (349027837/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1789585817/10000000000) := imul_nn (349027837/2000000000) (1789585817/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (228187611/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2442582969/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15055589737/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7604452187/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-71779999/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2830764101/10000000000) := imul_px (-71779999/250000000) (-2830764101/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (20522671/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (678485757/5000000000) := imul_nn (20522671/156250000) (678485757/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (84627613/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2054401837/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15712315209/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15887390131/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2861799877/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1411941043/5000000000) := imul_px (-2861799877/10000000000) (-1411941043/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (470257451/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (982766563/10000000000) := imul_nn (470257451/5000000000) (982766563/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1169247617/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-769480249/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (809128633/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1310301873/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2818694773/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-556769099/2000000000) := imul_px (-2818694773/10000000000) (-556769099/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (308672147/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (656982163/10000000000) := imul_nn (308672147/5000000000) (656982163/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-398794239/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-222082859/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16491244807/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8353632247/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1376168853/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2720502671/10000000000) := imul_px (-1376168853/5000000000) (-2720502671/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (338982507/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (375984631/10000000000) := imul_nn (338982507/10000000000) (375984631/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-210633753/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1254765683/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33321472121/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33790513619/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2670880763/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2641981461/10000000000) := imul_px (-2670880763/10000000000) (-2641981461/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (24182261/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (131825701/10000000000) := imul_nn (24182261/2500000000) (131825701/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9411160859/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2228952469/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6683640233/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (848058483/250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-322594571/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2552278069/10000000000) := imul_px (-322594571/1250000000) (-2552278069/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-115115511/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-80697619/10000000000) := imul_px (-115115511/10000000000) (-80697619/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11991917427/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2293617589/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16651542827/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33841641701/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-497123351/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2454987181/10000000000) := imul_px (-497123351/2000000000) (-2454987181/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-150882957/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-132714213/5000000000) := imul_px (-150882957/5000000000) (-132714213/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-7238767091/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6961537563/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (1650065987/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1343048531/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2386973589/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-235464811/1000000000) := imul_px (-2386973589/10000000000) (-235464811/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (-115622809/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-425358389/10000000000) := imul_px (-115622809/2500000000) (-425358389/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-16864507771/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-4069430809/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (4067353563/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16575427443/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-571592509/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-18020991/80000000) := imul_px (-571592509/2500000000) (-18020991/80000000) hp18 hc18 (by norm_num)
  have hi18 : (-120890971/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-141639981/2500000000) := imul_px (-120890971/2000000000) (-141639981/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-19150877807/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18530347111/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (31934373649/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16292147481/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1809063/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1816409/524288) := imul_nn (1809063/524288) (1816409/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7081/2048) (3673/524288) (by norm_num) hx19
  have hc19 : (-9526854603/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4741544157/5000000000) := cos_encl2 _ (7081/2048) (isub (-9526854603/10000000000) (-4741544157/5000000000) (imul_py (-4752544043/5000000000) (-9504854831/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-21766517/10000000000) (21766517/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-396695727/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1520155069/5000000000) := sin_encl2 _ (7081/2048) (iadd (-396695727/1250000000) (-1520155069/5000000000) (imul_py (-31069761/100000000) (-1553449927/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-16647429/2500000000) (16647429/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1092805931/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-53767223/250000000) := imul_px (-1092805931/5000000000) (-53767223/250000000) hp19 hc19 (by norm_num)
  have hi19 : (-364033219/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-68951813/1000000000) := imul_px (-364033219/5000000000) (-68951813/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-21336489669/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-20681036031/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (31206307211/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (31147243/9765625) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3681015/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3695881/1048576) := imul_nn (3681015/1048576) (3695881/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1801/512) (7433/1048576) (by norm_num) hx20
  have hc20 : (-9327491/10000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1855039937/2000000000) := cos_encl2 _ (1801/512) (isub (-9327491/10000000) (-1855039937/2000000000) (imul_py (-9301462191/10000000000) (-4650614247/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-26028809/10000000000) (26028809/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3737828313/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3605866227/10000000000) := sin_encl2 _ (1801/512) (iadd (-3737828313/10000000000) (-3605866227/10000000000) (imul_py (-1835946699/5000000000) (-1835900571/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13186983/2000000000) (13186983/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2085691759/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1024933963/5000000000) := imul_px (-2085691759/10000000000) (-1024933963/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-835804367/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-398457703/5000000000) := imul_px (-835804367/10000000000) (-398457703/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-5855545357/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-22730903957/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7592625711/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (15548930713/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1870315/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1878037/524288) := imul_nn (1870315/524288) (1878037/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7321/2048) (3861/524288) (by norm_num) hx21
  have hc21 : (-9107538333/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9045476551/10000000000) := cos_encl2 _ (7321/2048) (isub (-9107538333/10000000000) (-9045476551/10000000000) (imul_py (-1815326101/2000000000) (-9076384379/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-7726957/2500000000) (7726957/2500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2131919587/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2065019897/5000000000) := sin_encl2 _ (7321/2048) (iadd (-2131919587/5000000000) (-2065019897/5000000000) (imul_py (-1049249097/2500000000) (-209844129/500000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-33421393/5000000000) (33421393/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-99371453/500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1950547769/10000000000) := imul_px (-99371453/500000000) (-1950547769/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-930446579/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2226483/25000000) := imul_px (-930446579/10000000000) (-2226483/25000000) hp21 hs21 (by norm_num)
  have hS21 : (-3176201311/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-12340725863/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (5888011253/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (15103634113/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3797925/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3813467/1048576) := imul_nn (3797925/1048576) (3813467/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7433/2048) (7771/1048576) (by norm_num) hx22
  have hc22 : (-2217096619/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8798675327/10000000000) := cos_encl2 _ (7433/2048) (isub (-2217096619/2500000000) (-8798675327/10000000000) (imul_py (-1766730439/2000000000) (-1104176201/1250000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34734281/10000000000) (34734281/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1188079749/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4621257839/10000000000) := sin_encl2 _ (7433/2048) (iadd (-1188079749/2500000000) (-4621257839/10000000000) (imul_py (-1171713193/2500000000) (-4686724063/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-4091639/625000000) (4091639/625000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-236343461/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-92668441/500000000) := imul_px (-236343461/1250000000) (-92668441/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-253299633/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-38937203/400000000) := imul_px (-253299633/2500000000) (-38937203/400000000) hp22 hs22 (by norm_num)
  have hS22 : (-853136193/312500000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13267410273/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (28426857733/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (29233838151/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3852653/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3868307/1048576) := imul_nn (3852653/1048576) (3868307/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1885/512) (7827/1048576) (by norm_num) hx23
  have hc23 : (-172304409/200000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8538220941/10000000000) := cos_encl2 _ (1885/512) (isub (-172304409/200000000) (-8538220941/10000000000) (imul_py (-4288420083/5000000000) (-343064049/400000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-9595071/2500000000) (9595071/2500000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-650724051/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5077607079/10000000000) := sin_encl2 _ (1885/512) (iadd (-650724051/1250000000) (-5077607079/10000000000) (imul_py (-2570885683/5000000000) (-5141628121/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-32010521/5000000000) (32010521/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-898199499/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1758668167/10000000000) := imul_px (-898199499/5000000000) (-1758668167/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-271370893/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-52293247/500000000) := imul_px (-271370893/2500000000) (-52293247/500000000) hp23 hs23 (by norm_num)
  have hS23 : (-14548378587/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-28293488713/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (27341374161/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (28187973211/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (488149/131072) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (490155/131072) := imul_nn (488149/131072) (490155/131072) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7643/2048) (1003/131072) (by norm_num) hx24
  have hc24 : (-1670021089/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-413233511/500000000) := cos_encl2 _ (7643/2048) (isub (-1670021089/2000000000) (-413233511/500000000) (imul_py (-166150189/200000000) (-1661453243/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8519199/2000000000) (8519199/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-703751791/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2751354263/5000000000) := sin_encl2 _ (7643/2048) (iadd (-703751791/1250000000) (-2751354263/5000000000) (imul_py (-5566442917/10000000000) (-5566279937/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-63571411/10000000000) (63571411/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-852229597/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1666203947/10000000000) := imul_px (-852229597/5000000000) (-1666203947/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-71826411/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1109376953/10000000000) := imul_px (-71826411/625000000) (-1109376953/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-1925076023/625000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-1497984633/500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (5238430317/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (13539298129/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (1977677/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1985715/524288) := imul_nn (1977677/524288) (1985715/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7741/2048) (4019/524288) (by norm_num) hx25
  have hc25 : (-8077406371/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7985835173/10000000000) := cos_encl2 _ (7741/2048) (isub (-8077406371/10000000000) (-7985835173/10000000000) (imul_py (-8031738763/10000000000) (-8031502781/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-5708451/1250000000) (5708451/1250000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3009507589/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5895703399/10000000000) := sin_encl2 _ (7741/2048) (iadd (-3009507589/5000000000) (-5895703399/10000000000) (imul_py (-5957446807/10000000000) (-595727177/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-61568371/10000000000) (61568371/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1615482623/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-788604517/5000000000) := imul_px (-1615482623/10000000000) (-788604517/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1203804041/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-291101571/2500000000) := imul_px (-1203804041/10000000000) (-291101571/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-32416698991/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15768450847/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (3123543443/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (12957094987/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1000869/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1004891/262144) := imul_nn (1000869/262144) (1004891/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7835/2048) (2011/262144) (by norm_num) hx26
  have hc26 : (-3899209611/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-770123003/1000000000) := cos_encl2 _ (7835/2048) (isub (-3899209611/5000000000) (-770123003/1000000000) (imul_py (-7749938647/10000000000) (-1549942121/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-1939223/400000000) (1939223/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-637914011/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6260049073/10000000000) := sin_encl2 _ (7835/2048) (iadd (-637914011/1000000000) (-6260049073/10000000000) (imul_py (-631968757/1000000000) (-6319501613/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-2972627/500000000) (2972627/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-19117461/125000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-745617001/5000000000) := imul_px (-19117461/125000000) (-745617001/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-312763289/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1212169743/10000000000) := imul_px (-312763289/2500000000) (-1212169743/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-33946095871/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-2064258481/625000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5934323597/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (24702020231/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1012481/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1016575/262144) := imul_nn (1012481/262144) (1016575/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3963/1024) (2047/262144) (by norm_num) hx27
  have hc27 : (-469597699/625000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-463085001/625000000) := cos_encl2 _ (3963/1024) (isub (-469597699/625000000) (-463085001/625000000) (imul_py (-466348459/625000000) (-466334241/625000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-81231/15625000) (81231/15625000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3357979697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3299613113/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3357979697/5000000000) (-3299613113/5000000000) (imul_py (-66576943/100000000) (-166437283/250000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-29132547/5000000000) (29132547/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-90374183/625000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-2815381/20000000) := imul_px (-90374183/625000000) (-2815381/20000000) hp27 hc27 (by norm_num)
  have hi27 : (-1292487899/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1253774691/10000000000) := imul_px (-1292487899/10000000000) (-1253774691/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-35392082799/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8608956549/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (22444806489/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1172412277/500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (255895/65536) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (256937/65536) := imul_nn (255895/65536) (256937/65536) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8013/2048) (521/65536) (by norm_num) hx28
  have hc28 : (-1806876447/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7116481363/10000000000) := cos_encl2 _ (8013/2048) (isub (-1806876447/2500000000) (-7116481363/10000000000) (imul_py (-1434421379/2000000000) (-112060629/156250000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-55398893/10000000000) (55398893/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1756395229/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6911326659/10000000000) := sin_encl2 _ (8013/2048) (iadd (-1756395229/2500000000) (-6911326659/10000000000) (imul_py (-6968563891/10000000000) (-1742085921/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2280681/400000000) (2280681/400000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-341467789/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-663747669/5000000000) := imul_px (-341467789/2500000000) (-663747669/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-265542183/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1289226157/10000000000) := imul_px (-265542183/2000000000) (-1289226157/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-7351590791/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17881660767/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (10558547787/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (22159019383/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4137733/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4154619/1048576) := imul_nn (4137733/1048576) (4154619/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4049/1024) (8443/1048576) (by norm_num) hx29
  have hc29 : (-3467624363/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3409055119/5000000000) := cos_encl2 _ (4049/1024) (isub (-3467624363/5000000000) (-3409055119/5000000000) (imul_py (-6876790943/10000000000) (-6876568021/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-58457783/10000000000) (58457783/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7315518861/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3602270713/5000000000) := sin_encl2 _ (4049/1024) (iadd (-7315518861/10000000000) (-3602270713/5000000000) (imul_py (-3630073909/5000000000) (-7259912469/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-55371043/10000000000) (55371043/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-321961067/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1249545969/10000000000) := imul_px (-321961067/2500000000) (-1249545969/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1358458709/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-660183349/5000000000) := imul_px (-1358458709/10000000000) (-660183349/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-38045798223/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-37012867503/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3951727373/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4167730537/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4179187/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4196109/1048576) := imul_nn (4179187/1048576) (4196109/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8179/2048) (8461/1048576) (by norm_num) hx30
  have hc30 : (-1329014817/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3261699203/5000000000) := cos_encl2 _ (8179/2048) (isub (-1329014817/2000000000) (-3261699203/5000000000) (imul_py (-3292171711/5000000000) (-6584129069/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-60730663/10000000000) (60730663/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3789755517/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7473007373/10000000000) := sin_encl2 _ (8179/2048) (iadd (-3789755517/5000000000) (-7473007373/10000000000) (imul_py (-3763190857/5000000000) (-7526136693/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-1328233/250000000) (1328233/250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1213219961/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-587642069/5000000000) := imul_px (-1213219961/10000000000) (-587642069/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1383824163/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-269273973/2000000000) := imul_px (-1383824163/10000000000) (-269273973/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-4907377273/1250000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-38188151641/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (9187406351/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (974614141/500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4219629/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4236563/1048576) := imul_nn (4219629/1048576) (4236563/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4129/1024) (8467/1048576) (by norm_num) hx31
  have hc31 : (-3175985981/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6226209153/10000000000) := cos_encl2 _ (4129/1024) (isub (-3175985981/5000000000) (-6226209153/10000000000) (imul_py (-251567723/400000000) (-157224701/250000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-62778887/10000000000) (62778887/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7825489541/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7723668621/10000000000) := sin_encl2 _ (4129/1024) (iadd (-7825489541/10000000000) (-7723668621/10000000000) (imul_py (-7774705813/10000000000) (-7774452349/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-3173983/625000000) (3173983/625000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1140848621/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-44134359/400000000) := imul_px (-1140848621/10000000000) (-44134359/400000000) hp31 hc31 (by norm_num)
  have hi31 : (-1405500371/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-684363381/5000000000) := imul_px (-1405500371/10000000000) (-684363381/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-8079973361/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-4911438827/1250000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (16969312331/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (9061778029/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (1064571/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1068933/262144) := imul_nn (1064571/262144) (1068933/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4167/1024) (2181/262144) (by norm_num) hx32
  have hc32 : (-606299607/1000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1185925227/2000000000) := cos_encl2 _ (4167/1024) (isub (-606299607/1000000000) (-1185925227/2000000000) (imul_py (-5996414871/10000000000) (-2998103667/5000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-66581199/10000000000) (66581199/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-4026288447/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3976260659/5000000000) := sin_encl2 _ (4167/1024) (iadd (-4026288447/5000000000) (-3976260659/5000000000) (imul_py (-8002687593/10000000000) (-8002410619/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-49889301/10000000000) (49889301/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-267949301/2500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-20682469/200000000) := imul_px (-267949301/2500000000) (-20682469/200000000) hp32 hc32 (by norm_num)
  have hi32 : (-355877247/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-346728807/2500000000) := imul_px (-355877247/2500000000) (-346728807/2500000000) hp32 hs32 (by norm_num)
  have hS32 : (-41471664009/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-20162817033/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (15545803343/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1673664083/1000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4296097/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4313695/1048576) := imul_nn (4296097/1048576) (4313695/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (1051/256) (8799/1048576) (by norm_num) hx33
  have hc33 : (-5772331709/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1408568973/2500000000) := cos_encl2 _ (1051/256) (isub (-5772331709/10000000000) (-1408568973/2500000000) (imul_py (-5703404203/10000000000) (-2851601699/5000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-34463753/5000000000) (34463753/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8261943711/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8165935643/10000000000) := sin_encl2 _ (1051/256) (iadd (-8261943711/10000000000) (-8165935643/10000000000) (imul_py (-8214084277/10000000000) (-8213795077/10000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-23929717/5000000000) (23929717/5000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-125604357/1250000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-120936981/1250000000) := imul_px (-125604357/1250000000) (-120936981/1250000000) hp33 hc33 (by norm_num)
  have hi33 : (-1438221059/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-350555643/2500000000) := imul_px (-1438221059/10000000000) (-350555643/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-8495299773/2000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-20646564957/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (3526895571/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (7667209129/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4332995/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4350525/1048576) := imul_nn (4332995/1048576) (4350525/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (265/64) (8765/1048576) (by norm_num) hx34
  have hc34 : (-2740728751/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2670339779/5000000000) := cos_encl2 _ (265/64) (isub (-2740728751/5000000000) (-2670339779/5000000000) (imul_py (-5411163053/10000000000) (-5410974007/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-70294449/10000000000) (70294449/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4227354663/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2090988047/2500000000) := sin_encl2 _ (265/64) (iadd (-4227354663/5000000000) (-2090988047/2500000000) (imul_py (-1681895531/2000000000) (-8409183859/10000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-45231671/10000000000) (45231671/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-940062923/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-56461751/625000000) := imul_px (-940062923/10000000000) (-56461751/625000000) hp34 hc34 (by norm_num)
  have hi34 : (-1449971793/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1414781413/10000000000) := imul_px (-1449971793/10000000000) (-1414781413/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-10854140447/2500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-4219651793/1000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (12657610491/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (2783927369/2000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4368811/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4386389/1048576) := imul_nn (4368811/1048576) (4386389/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4275/1024) (8789/1048576) (by norm_num) hx35
  have hc35 : (-5192620899/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1262112409/2500000000) := cos_encl2 _ (4275/1024) (isub (-5192620899/10000000000) (-1262112409/2500000000) (imul_py (-2560312603/5000000000) (-5120445329/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-71995693/10000000000) (71995693/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-345296083/400000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1709251957/2000000000) := sin_encl2 _ (4275/1024) (iadd (-345296083/400000000) (-1709251957/2000000000) (imul_py (-1717896359/2000000000) (-1717836013/2000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-1073007/250000000) (1073007/250000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-219428507/2500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-841573573/10000000000) := imul_px (-219428507/2500000000) (-841573573/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1459143763/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1424656459/10000000000) := imul_px (-1459143763/10000000000) (-1424656459/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-5536784477/1250000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-43038091503/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (1399808341/1250000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (6247490193/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (1100857/262144) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (1105351/262144) := imul_nn (1100857/262144) (1105351/262144) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4309/1024) (2247/262144) (by norm_num) hx36
  have hc36 : (-2453849969/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-14866993/31250000) := cos_encl2 _ (4309/1024) (isub (-2453849969/5000000000) (-14866993/31250000) (imul_py (-4832657617/10000000000) (-4832480081/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-75042321/10000000000) (75042321/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8796160753/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4356495839/5000000000) := sin_encl2 _ (4309/1024) (iadd (-8796160753/10000000000) (-4356495839/5000000000) (imul_py (-350189481/400000000) (-4377207703/5000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-2588983/625000000) (2588983/625000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-817950673/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-390941817/5000000000) := imul_px (-817950673/10000000000) (-390941817/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-91626751/625000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1431977871/10000000000) := imul_px (-91626751/625000000) (-1431977871/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-45112226489/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-43819975137/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (1216554839/1250000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (2212600503/2000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4437095/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4455321/1048576) := imul_nn (4437095/1048576) (4455321/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2171/512) (9113/1048576) (by norm_num) hx37
  have hc37 : (-4625461843/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4470490609/10000000000) := cos_encl2 _ (2171/512) (isub (-4625461843/10000000000) (-4470490609/10000000000) (imul_py (-2274031053/5000000000) (-2273945173/5000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-77399737/10000000000) (77399737/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-559089421/625000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4433020747/5000000000) := sin_encl2 _ (2171/512) (iadd (-559089421/625000000) (-4433020747/5000000000) (imul_py (-8905904283/10000000000) (-8905567947/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-39526453/10000000000) (39526453/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-380210991/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-90581227/1250000000) := imul_px (-380210991/5000000000) (-90581227/1250000000) hp37 hc37 (by norm_num)
  have hi37 : (-1470621183/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-179644023/1250000000) := imul_px (-1470621183/10000000000) (-179644023/1250000000) hp37 hs37 (by norm_num)
  have hS37 : (-45872648471/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-44544624953/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (8261817529/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (9625850331/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4469865/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4488087/1048576) := imul_nn (4469865/1048576) (4488087/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2187/512) (9111/1048576) (by norm_num) hx38
  have hc38 : (-2173078519/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-837767309/2000000000) := cos_encl2 _ (2187/512) (isub (-2173078519/5000000000) (-837767309/2000000000) (imul_py (-213378867/500000000) (-4267416243/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-39289849/5000000000) (39289849/5000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9080740527/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1801247561/2000000000) := sin_encl2 _ (2187/512) (iadd (-9080740527/10000000000) (-1801247561/2000000000) (imul_py (-452182993/500000000) (-1130414809/1250000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-37080667/10000000000) (37080667/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-44065021/625000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-167482769/2500000000) := imul_px (-44065021/625000000) (-167482769/2500000000) hp38 hc38 (by norm_num)
  have hi38 : (-368272953/2500000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-57615603/400000000) := imul_px (-368272953/2500000000) (-57615603/400000000) hp38 hs38 (by norm_num)
  have hS38 : (-46577688807/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-45214556029/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (6788725717/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (255795633/312500000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (281353/65536) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (282487/65536) := imul_nn (281353/65536) (282487/65536) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4405/1024) (567/65536) (by norm_num) hx39
  have hc39 : (-1017801531/2500000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3912406589/10000000000) := cos_encl2 _ (4405/1024) (isub (-1017801531/2500000000) (-3912406589/10000000000) (imul_py (-1995940529/5000000000) (-798346331/2000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-39662533/5000000000) (39662533/5000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9203227199/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4566905333/5000000000) := sin_encl2 _ (4405/1024) (iadd (-9203227199/10000000000) (-4566905333/5000000000) (imul_py (-2292172627/2500000000) (-9168347357/10000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-34536691/10000000000) (34536691/10000000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-651915297/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-617584213/10000000000) := imul_px (-651915297/10000000000) (-617584213/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-368424271/2500000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-180224663/1250000000) := imul_px (-368424271/2500000000) (-180224663/1250000000) hp39 hs39 (by norm_num)
  have hS39 : (-5903700513/1250000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-22916070121/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (5315028633/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (842957869/1250000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4532877/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4551027/1048576) := imul_nn (4532877/1048576) (4551027/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8871/2048) (9075/1048576) (by norm_num) hx40
  have hc40 : (-949351237/2500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3636575797/10000000000) := cos_encl2 _ (8871/2048) (isub (-949351237/2500000000) (-3636575797/10000000000) (imul_py (-3717059977/10000000000) (-58076887/156250000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-80344971/10000000000) (80344971/10000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-186313493/200000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4625493839/5000000000) := sin_encl2 _ (8871/2048) (iadd (-186313493/200000000) (-4625493839/5000000000) (imul_py (-9283505003/10000000000) (-371326293/400000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-32169647/10000000000) (32169647/10000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-600422947/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-566766599/10000000000) := imul_px (-600422947/10000000000) (-566766599/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-368234683/2500000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1441782357/10000000000) := imul_px (-368234683/2500000000) (-1441782357/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-47830027051/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-46398906841/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (3842089901/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (1060376119/2000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4562829/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4581491/1048576) := imul_nn (4562829/1048576) (4581491/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4465/1024) (9331/1048576) (by norm_num) hx41
  have hc41 : (-22072749/62500000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-3364443421/10000000000) := cos_encl2 _ (4465/1024) (isub (-22072749/62500000) (-3364443421/10000000000) (imul_py (-3448109893/10000000000) (-430996671/1250000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-83529947/10000000000) (83529947/10000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9417405193/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4677832951/5000000000) := sin_encl2 _ (4465/1024) (iadd (-9417405193/10000000000) (-4677832951/5000000000) (imul_py (-293335043/312500000) (-9386349719/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-30683817/10000000000) (30683817/10000000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-275774957/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-258935077/5000000000) := imul_px (-275774957/5000000000) (-258935077/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-294150551/2000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-144006587/1000000000) := imul_px (-294150551/2000000000) (-144006587/1000000000) hp41 hs41 (by norm_num)
  have hS41 : (-9676315393/2000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-9383355399/2000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (1185668573/5000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (154472589/400000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (1148123/262144) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (1152805/262144) := imul_nn (1148123/262144) (1152805/262144) hT hL42 (by norm_num)
  have hd42 := dtrig _ (2247/512) (2341/262144) (by norm_num) hx42
  have hc42 : (-12756217/39062500) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3096137359/10000000000) := cos_encl2 _ (2247/512) (isub (-12756217/39062500) (-3096137359/10000000000) (imul_py (-25447423/80000000) (-795200259/2500000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-84663677/10000000000) (84663677/10000000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9509002203/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9451811483/10000000000) := sin_encl2 _ (2247/512) (iadd (-9509002203/10000000000) (-9451811483/10000000000) (imul_py (-474029793/500000000) (-4740108913/5000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-28406343/10000000000) (28406343/10000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-251946089/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-235409707/5000000000) := imul_px (-251946089/5000000000) (-235409707/5000000000) hp42 hc42 (by norm_num)
  have hi42 : (-1467272237/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1437305853/10000000000) := imul_px (-1467272237/10000000000) (-1437305853/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-48885469143/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-47387596409/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (904064909/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (303063609/1250000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (2310881/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2320159/524288) := imul_nn (2310881/524288) (2320159/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9045/2048) (4639/524288) (by norm_num) hx43
  have hc43 : (-3000502643/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2831114753/10000000000) := cos_encl2 _ (9045/2048) (isub (-3000502643/10000000000) (-2831114753/10000000000) (imul_py (-291586577/1000000000) (-1457875813/5000000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-84636873/10000000000) (84636873/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9591244549/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4769634917/5000000000) := sin_encl2 _ (9045/2048) (iadd (-9591244549/10000000000) (-4769634917/5000000000) (imul_py (-9565444413/10000000000) (-956506997/1000000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-3225017/1250000000) (3225017/1250000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-457572819/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-425443721/10000000000) := imul_px (-457572819/10000000000) (-425443721/10000000000) hp43 hc43 (by norm_num)
  have hi43 : (-1462652537/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-716753437/5000000000) := imul_px (-1462652537/10000000000) (-716753437/5000000000) hp43 hs43 (by norm_num)
  have hS43 : (-24671520981/5000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-4781304013/1000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-139646907/2500000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (495500999/5000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (4649787/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4668613/1048576) := imul_nn (4649787/1048576) (4668613/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (2275/512) (9413/1048576) (by norm_num) hx44
  have hc44 : (-2744501027/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-2571313339/10000000000) := cos_encl2 _ (2275/512) (isub (-2744501027/10000000000) (-2571313339/10000000000) (imul_py (-664490183/2500000000) (-1328926817/5000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-17308059/2000000000) (17308059/2000000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9664153119/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4808021997/5000000000) := sin_encl2 _ (2275/512) (iadd (-9664153119/10000000000) (-4808021997/5000000000) (imul_py (-4820146387/5000000000) (-9639904339/10000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-4772069/2000000000) (4772069/2000000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-413749511/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-38195167/1000000000) := imul_px (-413749511/10000000000) (-38195167/1000000000) hp44 hc44 (by norm_num)
  have hi44 : (-728463677/5000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1428400037/10000000000) := imul_px (-728463677/5000000000) (-1428400037/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-49756791473/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-240974959/50000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-1007757491/5000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-437398039/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (2338679/524288) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (2348169/524288) := imul_nn (2338679/524288) (2348169/524288) hT hL45 (by norm_num)
  have hd45 := dtrig _ (4577/1024) (4745/524288) (by norm_num) hx45
  have hc45 : (-2490730971/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-2314928389/10000000000) := cos_encl2 _ (4577/1024) (isub (-2490730971/10000000000) (-2314928389/10000000000) (imul_py (-480575777/2000000000) (-96111219/400000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-43926043/5000000000) (43926043/5000000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-1945752727/2000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-9684872203/10000000000) := sin_encl2 _ (4577/1024) (iadd (-1945752727/2000000000) (-9684872203/10000000000) (imul_py (-9707016693/10000000000) (-1941323829/2000000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-10873471/5000000000) (10873471/5000000000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-371296593/10000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-67999073/2000000000) := imul_px (-371296593/10000000000) (-67999073/2000000000) hp45 hc45 (by norm_num)
  have hi45 : (-1450279791/10000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-28448497/200000000) := imul_px (-1450279791/10000000000) (-28448497/200000000) hp45 hs45 (by norm_num)
  have hS45 : (-25064044033/5000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-9706997433/2000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-3465794773/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-1859822889/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (2352257/524288) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (2361727/524288) := imul_nn (2352257/524288) (2361727/524288) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9207/2048) (4735/524288) (by norm_num) hx46
  have hc46 : (-559773623/2500000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1031304263/5000000000) := cos_encl2 _ (9207/2048) (isub (-559773623/2500000000) (-1031304263/5000000000) (imul_py (-2150895369/10000000000) (-2150807649/10000000000) pt132.1 hd46.1 (by norm_num)) (imul_nx (-88199123/10000000000) (88199123/10000000000) pt132.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-9785368703/10000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9746119679/10000000000) := sin_encl2 _ (9207/2048) (iadd (-9785368703/10000000000) (-9746119679/10000000000) (imul_py (-976594333/1000000000) (-2441386263/2500000000) pt132.2 hd46.1 (by norm_num)) (imul_nx (-19425373/10000000000) (19425373/10000000000) pt132.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-412671/12500000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-299600327/10000000000) := imul_px (-412671/12500000) (-299600327/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-288555067/2000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1415654309/10000000000) := imul_px (-288555067/2000000000) (-1415654309/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-25229112433/5000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-12208646873/2500000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-1227142527/2500000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-1637738599/5000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (4731061/1048576) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (4750155/1048576) := imul_nn (4731061/1048576) (4750155/1048576) hT hL47 (by norm_num)
  have hd47 := dtrig _ (9259/2048) (9547/1048576) (by norm_num) hx47
  have hc47 : (-248956263/1250000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1812801689/10000000000) := cos_encl2 _ (9259/2048) (isub (-248956263/1250000000) (-1812801689/10000000000) (imul_py (-47556633/250000000) (-1902186473/10000000000) pt135.1 hd47.1 (by norm_num)) (imul_nx (-5586549/625000000) (5586549/625000000) pt135.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-4917360923/5000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-153119933/156250000) := sin_encl2 _ (9259/2048) (iadd (-4917360923/5000000000) (-153119933/156250000) (imul_py (-2454350559/2500000000) (-4908497661/5000000000) pt135.2 hd47.1 (by norm_num)) (imul_nx (-1731961/1000000000) (1731961/1000000000) pt135.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-145256163/5000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-130238459/5000000000) := imul_px (-145256163/5000000000) (-130238459/5000000000) hp47 hc47 (by norm_num)
  have hi47 : (-717271551/5000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-1408090773/10000000000) := imul_px (-717271551/5000000000) (-1408090773/10000000000) hp47 hs47 (by norm_num)
  have hS47 : (-6343592149/1250000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-4909506441/1000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-634311321/1000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-4683567971/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (594557/131072) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (596995/131072) := imul_nn (594557/131072) (596995/131072) hT hL48 (by norm_num)
  have hd48 := dtrig _ (9309/2048) (1219/131072) (by norm_num) hx48
  have hc48 : (-876874177/5000000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-785129449/5000000000) := cos_encl2 _ (9309/2048) (isub (-876874177/5000000000) (-785129449/5000000000) (imul_py (-831019783/5000000000) (-830983843/5000000000) pt138.1 hd48.1 (by norm_num)) (imul_nx (-22927197/2500000000) (22927197/2500000000) pt138.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-9876371333/10000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-9845030167/10000000000) := sin_encl2 _ (9309/2048) (iadd (-9876371333/10000000000) (-9845030167/10000000000) (imul_py (-9860913979/10000000000) (-9860487521/10000000000) pt138.2 hd48.1 (by norm_num)) (imul_nx (-7728677/5000000000) (7728677/5000000000) pt138.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-63283007/2500000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-111622799/5000000000) := imul_px (-63283007/2500000000) (-111622799/5000000000) hp48 hc48 (by norm_num)
  have hi48 : (-1425532859/10000000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-1399679793/10000000000) := imul_px (-1425532859/10000000000) (-1399679793/10000000000) hp48 hs48 (by norm_num)
  have hS48 : (-2550093461/500000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-6164788751/1250000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-7768646069/10000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-1520811941/2500000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (2391109/524288) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (2400699/524288) := imul_nn (2391109/524288) (2400699/524288) hT hL49 (by norm_num)
  have hd49 := dtrig _ (9359/2048) (4795/524288) (by norm_num) hx49
  have hc49 : (-1511352727/10000000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-1330234267/10000000000) := cos_encl2 _ (9359/2048) (isub (-1511352727/10000000000) (-1330234267/10000000000) (imul_py (-1420823209/10000000000) (-284152757/2000000000) pt141.1 hd49.1 (by norm_num)) (imul_nx (-45264759/5000000000) (45264759/5000000000) pt141.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-396461717/400000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-4942569997/5000000000) := sin_encl2 _ (9359/2048) (iadd (-396461717/400000000) (-4942569997/5000000000) (imul_py (-197970969/200000000) (-9898134469/10000000000) pt141.2 hd49.1 (by norm_num)) (imul_nx (-519779/400000000) (519779/400000000) pt141.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-21590779/1000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-93583079/5000000000) := imul_px (-21590779/1000000000) (-93583079/5000000000) hp49 hc49 (by norm_num)
  have hi49 : (-176992049/1250000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-1390855523/10000000000) := imul_px (-176992049/1250000000) (-1390855523/10000000000) hp49 hs49 (by norm_num)
  have hS49 : (-5121777701/1000000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-24752738083/5000000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-9184582461/10000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-7474103287/10000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (4807093/1048576) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (4826699/1048576) := imul_nn (4807093/1048576) (4826699/1048576) hT hL50 (by norm_num)
  have hd50 := dtrig _ (147/32) (9803/1048576) (by norm_num) hx50
  have hc50 : (-638220089/5000000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-545362697/5000000000) := cos_encl2 _ (147/32) (isub (-638220089/5000000000) (-545362697/5000000000) (imul_py (-1183608649/10000000000) (-1183556923/10000000000) pt144.1 hd50.1 (by norm_num)) (imul_nx (-92831529/10000000000) (92831529/10000000000) pt144.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-9940771873/10000000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-9918207131/10000000000) := sin_encl2 _ (147/32) (iadd (-9940771873/10000000000) (-9918207131/10000000000) (imul_py (-992970647/1000000000) (-4964636267/5000000000) pt144.2 hd50.1 (by norm_num)) (imul_nx (-11065403/10000000000) (11065403/10000000000) pt144.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-180516081/10000000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-7595621/500000000) := imul_px (-180516081/10000000000) (-7595621/500000000) hp50 hc50 (by norm_num)
  have hi50 : (-1405838839/10000000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-69068661/500000000) := imul_px (-1405838839/10000000000) (-69068661/500000000) hp50 hs50 (by norm_num)
  have hS50 : (-51398293091/10000000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-24828694293/5000000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-105904213/100000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-8855476507/10000000000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (2415583/524288) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (2425377/524288) := imul_nn (2415583/524288) (2425377/524288) hT hL51 (by norm_num)
  have hd51 := dtrig _ (9455/2048) (4897/524288) (by norm_num) hx51
  have hc51 : (-1048413541/10000000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-862420731/10000000000) := cos_encl2 _ (9455/2048) (isub (-1048413541/10000000000) (-862420731/10000000000) (imul_py (-38217519/400000000) (-955396297/10000000000) pt147.1 hd51.1 (by norm_num)) (imul_nx (-46487783/5000000000) (46487783/5000000000) pt147.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-9963176337/10000000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-2486223499/2500000000) := sin_encl2 _ (9455/2048) (iadd (-9963176337/10000000000) (-2486223499/2500000000) (imul_py (-622140767/625000000) (-9953818061/10000000000) pt147.2 hd51.1 (by norm_num)) (imul_nx (-1784813/2000000000) (1784813/2000000000) pt147.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-146807439/10000000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-59461157/5000000000) := imul_px (-146807439/10000000000) (-59461157/5000000000) hp51 hc51 (by norm_num)
  have hi51 : (-1395125437/10000000000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-274267481/2000000000) := imul_px (-1395125437/10000000000) (-274267481/2000000000) hp51 hs51 (by norm_num)
  have hS51 : (-5154510053/1000000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-497763109/100000000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-11985546737/10000000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-1278351739/1250000000) := SI_step 50 hI50 hi51 (by norm_num)
  have hL52 := logb52
  have hp52 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-σ) ∧ (((52:ℕ)):ℝ)^(-σ) ≤ (290823/2097152) := rpow_mid 52 (by norm_num) rp151 rp152 h1 h2
  have hx52 : (606911/131072) ≤ t * Real.log (((52:ℕ)):ℝ) ∧ t * Real.log (((52:ℕ)):ℝ) ≤ (609345/131072) := imul_nn (606911/131072) (609345/131072) hT hL52 (by norm_num)
  have hd52 := dtrig _ (4751/1024) (1217/131072) (by norm_num) hx52
  have hc52 : (-204842081/2500000000) ≤ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ≤ (-634128599/10000000000) := cos_encl2 _ (4751/1024) (isub (-204842081/2500000000) (-634128599/10000000000) (imul_py (-363382063/5000000000) (-726732797/10000000000) pt150.1 hd52.1 (by norm_num)) (imul_nx (-46302099/5000000000) (46302099/5000000000) pt150.2 hd52.2 (by norm_num)) (by norm_num))
  have hs52 : (-9980303717/10000000000) ≤ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ≤ (-996637783/1000000000) := sin_encl2 _ (4751/1024) (iadd (-9980303717/10000000000) (-996637783/1000000000) (imul_py (-9973555731/10000000000) (-1246640727/1250000000) pt150.2 hd52.1 (by norm_num)) (imul_nx (-3373993/5000000000) (3373993/5000000000) pt150.1 hd52.2 (by norm_num)) (by norm_num))
  have hr52 : (-113626077/10000000000) ≤ rr 52 σ t ∧ rr 52 σ t ≤ (-8659087/1000000000) := imul_px (-113626077/10000000000) (-8659087/1000000000) hp52 hc52 (by norm_num)
  have hi52 : (-1384020743/10000000000) ≤ ii 52 σ t ∧ ii 52 σ t ≤ (-1360918489/10000000000) := imul_px (-1384020743/10000000000) (-1360918489/10000000000) hp52 hs52 (by norm_num)
  have hS52 : (-51658726607/10000000000) ≤ SR 52 σ t ∧ SR 52 σ t ≤ (-4986290177/1000000000) := SR_step 51 hS51 hr52 (by norm_num)
  have hI52 : (-334239187/250000000) ≤ SI 52 σ t ∧ SI 52 σ t ≤ (-11587732401/10000000000) := SI_step 51 hI51 hi52 (by norm_num)
  have hL53 := logb53
  have hp53 : (567265/4194304) ≤ (((53:ℕ)):ℝ)^(-σ) ∧ (((53:ℕ)):ℝ)^(-σ) ≤ (1152265/8388608) := rpow_mid 53 (by norm_num) rp154 rp155 h1 h2
  have hx53 : (2439347/524288) ≤ t * Real.log (((53:ℕ)):ℝ) ∧ t * Real.log (((53:ℕ)):ℝ) ≤ (2449229/524288) := imul_nn (2439347/524288) (2449229/524288) hT hL53 (by norm_num)
  have hd53 := dtrig _ (2387/512) (4941/524288) (by norm_num) hx53
  have hc53 : (-596707231/10000000000) ≤ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ≤ (-81687783/2000000000) := cos_encl2 _ (2387/512) (isub (-596707231/10000000000) (-81687783/2000000000) (imul_py (-502584233/10000000000) (-502561913/10000000000) pt153.1 hd53.1 (by norm_num)) (imul_nx (-47061499/5000000000) (47061499/5000000000) pt153.2 hd53.2 (by norm_num)) (by norm_num))
  have hs53 : (-999209893/1000000000) ≤ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ≤ (-9982182491/10000000000) := sin_encl2 _ (2387/512) (iadd (-999209893/1000000000) (-9982182491/10000000000) (imul_py (-998736247/1000000000) (-9986918951/10000000000) pt153.2 hd53.1 (by norm_num)) (imul_nx (-236823/500000000) (236823/500000000) pt153.1 hd53.2 (by norm_num)) (by norm_num))
  have hr53 : (-81964119/10000000000) ≤ rr 53 σ t ∧ rr 53 σ t ≤ (-55239939/10000000000) := imul_px (-81964119/10000000000) (-55239939/10000000000) hp53 hc53 (by norm_num)
  have hi53 : (-171565203/1250000000) ≤ ii 53 σ t ∧ ii 53 σ t ≤ (-337513849/2500000000) := imul_px (-171565203/1250000000) (-337513849/2500000000) hp53 hs53 (by norm_num)
  have hS53 : (-25870345363/5000000000) ≤ SR 53 σ t ∧ SR 53 σ t ≤ (-49918141709/10000000000) := SR_step 52 hS52 hr53 (by norm_num)
  have hI53 : (-921380569/625000000) ≤ SI 53 σ t ∧ SI 53 σ t ≤ (-12937787797/10000000000) := SI_step 52 hI52 hi53 (by norm_num)
  have e1 := imul_nx (24764078113/10000000000) (25870345363/10000000000) hM hS53 (by norm_num)
  have e2 := imul_px (-4336247303/2500000000) (-7580735037/5000000000) hT hI53 (by norm_num)
  have e3 := icmul (-4344098307/10000000000) (-2927716767/10000000000) (((53:ℕ)):ℝ) (by positivity) hr53 (by norm_num)
  have hPR : (1537495297/5000000000) ≤ PRe 53 σ t ∧ PRe 53 σ t ≤ (3890579261/5000000000) := iadd (1537495297/5000000000) (3890579261/5000000000) (iadd (7419088901/10000000000) (10708875289/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-60876156433/10000000000) (-11699564463/2000000000) hT hS53 (by norm_num)
  have f2 := imul_nx (401147229/625000000) (921380569/1250000000) hM hI53 (by norm_num)
  have f3 := icmul (-9092955759/1250000000) (-17888233997/2500000000) (((53:ℕ)):ℝ) (by positivity) hi53 (by norm_num)
  have hPI : (3305735003/10000000000) ≤ PIm 53 σ t ∧ PIm 53 σ t ≤ (7827468093/10000000000) := isub (3305735003/10000000000) (7827468093/10000000000) (isub (-13649440197/2000000000) (-64916177979/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1537495297/5000000000)^2 ≤ PRe 53 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3305735003/10000000000)^2 ≤ PIm 53 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 53 σ t (1/2) (129/256) (753/640) (1152265/8388608) (1537495297/5000000000) (3305735003/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp53.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨46, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (60253889/125000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4850648721/10000000000) := imul_nn (60253889/125000000) (4850648721/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5104874231/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5135024931/10000000000) := imul_nn (5104874231/10000000000) (5135024931/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (185253889/125000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14850648721/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5104874231/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5135024931/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (392936129/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (803636191/5000000000) := imul_nn (392936129/2500000000) (803636191/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5495887651/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (44222713/80000000) := imul_nn (5495887651/10000000000) (44222713/80000000) hp3 hs3 (by norm_num)
  have hS3 : (4098013909/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16457921103/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5300380941/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1332858007/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-60136741/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-265810359/10000000000) := imul_px (-60136741/2000000000) (-265810359/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2468544807/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4965840201/10000000000) := imul_nn (2468544807/5000000000) (4965840201/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16091371931/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2024013843/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1942231437/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15628704257/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1409823139/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-683894517/5000000000) := imul_px (-1409823139/10000000000) (-683894517/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4188147301/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2112810333/5000000000) := imul_nn (4188147301/10000000000) (2112810333/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1835193599/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1482432171/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19725998797/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19854324923/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2075609269/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1015697747/5000000000) := imul_px (-2075609269/10000000000) (-1015697747/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (864520689/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3500068761/10000000000) := imul_nn (864520689/2500000000) (3500068761/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12605939523/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1599115777/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23184081553/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5838598421/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-494201519/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1212652453/5000000000) := imul_px (-494201519/2000000000) (-1212652453/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2800763513/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2845726141/10000000000) := imul_nn (2800763513/10000000000) (2845726141/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1266866491/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1036762131/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12992422533/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1048004793/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-269433689/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-41404363/156250000) := imul_px (-269433689/1000000000) (-41404363/156250000) hp8 hc8 (by norm_num)
  have hi8 : (222667917/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2271966763/10000000000) := imul_nn (222667917/1000000000) (2271966763/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3720297519/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3858871039/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7052881059/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7118021647/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-175409269/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-276435699/1000000000) := imul_px (-175409269/625000000) (-276435699/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (1730224983/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (887145803/5000000000) := imul_nn (1730224983/10000000000) (887145803/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2317023367/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (38698321/78125000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29941749219/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15123189097/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2845491109/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2805416557/10000000000) := imul_px (-2845491109/10000000000) (-2805416557/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (260337979/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (336205283/2500000000) := imul_nn (260337979/2000000000) (336205283/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2861689/16000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2147968531/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15621719557/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15795599663/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2835119661/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-349694301/1250000000) := imul_px (-2835119661/10000000000) (-349694301/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (931746273/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (243401087/2500000000) := imul_nn (931746273/10000000000) (243401087/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-261641009/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-649585877/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32175185387/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16282401837/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-558293353/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-137847707/500000000) := imul_px (-558293353/2000000000) (-137847707/500000000) hp12 hc12 (by norm_num)
  have hi12 : (7642261/125000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (162658963/2500000000) := imul_nn (7642261/125000000) (162658963/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-3838030801/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3406540017/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32786566267/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16607719763/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1362449353/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2693381331/10000000000) := imul_px (-1362449353/5000000000) (-2693381331/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (335603109/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (372236311/10000000000) := imul_nn (335603109/10000000000) (372236311/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6562929507/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1524980337/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1035067793/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33587675837/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-528697749/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2614885427/10000000000) := imul_px (-528697749/2000000000) (-2614885427/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (19147399/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (32618431/2500000000) := imul_nn (19147399/2000000000) (32618431/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-2301604563/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-348592271/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33217906371/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33718149561/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2553600561/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2525421317/10000000000) := imul_px (-2553600561/10000000000) (-2525421317/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-7119013/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-15969693/2000000000) := imul_px (-7119013/625000000) (-15969693/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11760018813/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2810057023/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (33104002163/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (4204787637/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1229421161/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2428541663/10000000000) := imul_px (-1229421161/5000000000) (-2428541663/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-298515369/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-65642297/2500000000) := imul_px (-298515369/10000000000) (-65642297/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-2843772227/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2733753951/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16402743397/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8343932977/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-73771941/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-145545777/625000000) := imul_px (-73771941/312500000) (-145545777/625000000) hp17 hc17 (by norm_num)
  have hi17 : (-457400971/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-210338409/5000000000) := imul_px (-457400971/10000000000) (-210338409/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-16579563247/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15997502187/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32348085823/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3295505509/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1130350591/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1113666803/5000000000) := imul_px (-1130350591/5000000000) (-1113666803/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-597668699/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-560199141/10000000000) := imul_px (-597668699/10000000000) (-560199141/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-18840264429/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18224835793/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (7937604281/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32394855949/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (1809063/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1816409/524288) := imul_nn (1809063/524288) (1816409/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7081/2048) (3673/524288) (by norm_num) hx19
  have hc19 : (-9526854603/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4741544157/5000000000) := cos_encl2 _ (7081/2048) (isub (-9526854603/10000000000) (-4741544157/5000000000) (imul_py (-4752544043/5000000000) (-9504854831/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-21766517/10000000000) (21766517/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-396695727/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1520155069/5000000000) := sin_encl2 _ (7081/2048) (iadd (-396695727/1250000000) (-1520155069/5000000000) (imul_py (-31069761/100000000) (-1553449927/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-16647429/2500000000) (16647429/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1080308803/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2126093801/10000000000) := imul_px (-1080308803/5000000000) (-2126093801/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-179935101/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-170408213/2500000000) := imul_px (-179935101/2500000000) (-170408213/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-4200176407/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10175464797/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (387883459/125000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (31713223097/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp192 rp193 h1 h2
  have hx20 : (3681015/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3695881/1048576) := imul_nn (3681015/1048576) (3695881/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1801/512) (7433/1048576) (by norm_num) hx20
  have hc20 : (-9327491/10000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1855039937/2000000000) := cos_encl2 _ (1801/512) (isub (-9327491/10000000) (-1855039937/2000000000) (imul_py (-9301462191/10000000000) (-4650614247/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-26028809/10000000000) (26028809/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3737828313/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3605866227/10000000000) := sin_encl2 _ (1801/512) (iadd (-3737828313/10000000000) (-3605866227/10000000000) (imul_py (-1835946699/5000000000) (-1835900571/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13186983/2000000000) (13186983/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2061427363/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-506504963/2500000000) := imul_px (-2061427363/10000000000) (-506504963/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-206520209/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-787644127/10000000000) := imul_px (-206520209/2500000000) (-787644127/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-11531154699/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11188474723/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7551148971/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3092557897/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (1870315/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1878037/524288) := imul_nn (1870315/524288) (1878037/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7321/2048) (3861/524288) (by norm_num) hx21
  have hc21 : (-9107538333/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9045476551/10000000000) := cos_encl2 _ (7321/2048) (isub (-9107538333/10000000000) (-9045476551/10000000000) (imul_py (-1815326101/2000000000) (-9076384379/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-7726957/2500000000) (7726957/2500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2131919587/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2065019897/5000000000) := sin_encl2 _ (7321/2048) (iadd (-2131919587/5000000000) (-2065019897/5000000000) (imul_py (-1049249097/2500000000) (-209844129/500000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-33421393/5000000000) (33421393/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-981966679/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1927487681/10000000000) := imul_px (-981966679/5000000000) (-1927487681/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-229861673/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-440032141/5000000000) := imul_px (-229861673/2500000000) (-440032141/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-6256560689/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-24304437127/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (3660643649/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (469461167/156250000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp196 rp197 h1 h2
  have hx22 : (3797925/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3813467/1048576) := imul_nn (3797925/1048576) (3813467/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7433/2048) (7771/1048576) (by norm_num) hx22
  have hc22 : (-2217096619/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8798675327/10000000000) := cos_encl2 _ (7433/2048) (isub (-2217096619/2500000000) (-8798675327/10000000000) (imul_py (-1766730439/2000000000) (-1104176201/1250000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34734281/10000000000) (34734281/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1188079749/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4621257839/10000000000) := sin_encl2 _ (7433/2048) (iadd (-1188079749/2500000000) (-4621257839/10000000000) (imul_py (-1171713193/2500000000) (-4686724063/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-4091639/625000000) (4091639/625000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-934027773/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-91556257/500000000) := imul_px (-934027773/5000000000) (-91556257/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1001038451/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-192349441/2000000000) := imul_px (-1001038451/10000000000) (-192349441/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-13447149151/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-26135562267/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (28284110741/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (29083767483/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp198 rp199 h1 h2
  have hx23 : (3852653/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3868307/1048576) := imul_nn (3852653/1048576) (3868307/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1885/512) (7827/1048576) (by norm_num) hx23
  have hc23 : (-172304409/200000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8538220941/10000000000) := cos_encl2 _ (1885/512) (isub (-172304409/200000000) (-8538220941/10000000000) (imul_py (-4288420083/5000000000) (-343064049/400000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-9595071/2500000000) (9595071/2500000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-650724051/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5077607079/10000000000) := sin_encl2 _ (1885/512) (iadd (-650724051/1250000000) (-5077607079/10000000000) (imul_py (-2570885683/5000000000) (-5141628121/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-32010521/5000000000) (32010521/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1774530783/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1737259529/10000000000) := imul_px (-1774530783/10000000000) (-1737259529/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1072269587/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-516566703/5000000000) := imul_px (-1072269587/10000000000) (-516566703/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-5733765817/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-6968205449/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (13605920577/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (28050634077/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp200 rp201 h1 h2
  have hx24 : (488149/131072) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (490155/131072) := imul_nn (488149/131072) (490155/131072) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7643/2048) (1003/131072) (by norm_num) hx24
  have hc24 : (-1670021089/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-413233511/500000000) := cos_encl2 _ (7643/2048) (isub (-1670021089/2000000000) (-413233511/500000000) (imul_py (-166150189/200000000) (-1661453243/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8519199/2000000000) (8519199/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-703751791/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2751354263/5000000000) := sin_encl2 _ (7643/2048) (iadd (-703751791/1250000000) (-2751354263/5000000000) (imul_py (-5566442917/10000000000) (-5566279937/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-63571411/10000000000) (63571411/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-841715329/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1645647217/10000000000) := imul_px (-841715329/5000000000) (-1645647217/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-283761049/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-136961257/1250000000) := imul_px (-283761049/2500000000) (-136961257/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (-30352259743/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-29518469013/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (13038398479/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (26954944021/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp202 rp203 h1 h2
  have hx25 : (1977677/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1985715/524288) := imul_nn (1977677/524288) (1985715/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7741/2048) (4019/524288) (by norm_num) hx25
  have hc25 : (-8077406371/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7985835173/10000000000) := cos_encl2 _ (7741/2048) (isub (-8077406371/10000000000) (-7985835173/10000000000) (imul_py (-8031738763/10000000000) (-8031502781/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-5708451/1250000000) (5708451/1250000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3009507589/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5895703399/10000000000) := sin_encl2 _ (7741/2048) (iadd (-3009507589/5000000000) (-5895703399/10000000000) (imul_py (-5957446807/10000000000) (-595727177/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-61568371/10000000000) (61568371/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1595296829/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1557501977/10000000000) := imul_px (-1595296829/10000000000) (-1557501977/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1188762257/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1149857153/10000000000) := imul_px (-1188762257/10000000000) (-1149857153/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-7986889143/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-3107597099/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (24888034701/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (6451271717/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp204 rp205 h1 h2
  have hx26 : (1000869/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1004891/262144) := imul_nn (1000869/262144) (1004891/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7835/2048) (2011/262144) (by norm_num) hx26
  have hc26 : (-3899209611/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-770123003/1000000000) := cos_encl2 _ (7835/2048) (isub (-3899209611/5000000000) (-770123003/1000000000) (imul_py (-7749938647/10000000000) (-1549942121/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-1939223/400000000) (1939223/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-637914011/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6260049073/10000000000) := sin_encl2 _ (7835/2048) (iadd (-637914011/1000000000) (-6260049073/10000000000) (imul_py (-631968757/1000000000) (-6319501613/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-2972627/500000000) (2972627/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-377513909/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-147237571/1000000000) := imul_px (-377513909/2500000000) (-147237571/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-19300499/156250000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-598420263/5000000000) := imul_px (-19300499/156250000) (-598420263/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-2091100763/625000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-325483467/100000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (4730560553/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (12304123171/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp206 rp207 h1 h2
  have hx27 : (1012481/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1016575/262144) := imul_nn (1012481/262144) (1016575/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3963/1024) (2047/262144) (by norm_num) hx27
  have hc27 : (-469597699/625000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-463085001/625000000) := cos_encl2 _ (3963/1024) (isub (-469597699/625000000) (-463085001/625000000) (imul_py (-466348459/625000000) (-466334241/625000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-81231/15625000) (81231/15625000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3357979697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3299613113/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3357979697/5000000000) (-3299613113/5000000000) (imul_py (-66576943/100000000) (-166437283/250000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-29132547/5000000000) (29132547/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-713745053/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1389683827/10000000000) := imul_px (-713745053/5000000000) (-1389683827/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1275954611/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-618868427/5000000000) := imul_px (-1275954611/10000000000) (-618868427/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17442551157/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-33938030527/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (11188424077/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1460656843/625000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp208 rp209 h1 h2
  have hx28 : (255895/65536) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (256937/65536) := imul_nn (255895/65536) (256937/65536) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8013/2048) (521/65536) (by norm_num) hx28
  have hc28 : (-1806876447/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7116481363/10000000000) := cos_encl2 _ (8013/2048) (isub (-1806876447/2500000000) (-7116481363/10000000000) (imul_py (-1434421379/2000000000) (-112060629/156250000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-55398893/10000000000) (55398893/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1756395229/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6911326659/10000000000) := sin_encl2 _ (8013/2048) (iadd (-1756395229/2500000000) (-6911326659/10000000000) (imul_py (-6968563891/10000000000) (-1742085921/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2280681/400000000) (2280681/400000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-168525973/1250000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1310328113/10000000000) := imul_px (-168525973/1250000000) (-1310328113/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-131054103/1000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1272553831/10000000000) := imul_px (-131054103/1000000000) (-1272553831/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-18116655049/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-440604483/125000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (5266576781/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (22097955657/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp210 rp211 h1 h2
  have hx29 : (4137733/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4154619/1048576) := imul_nn (4137733/1048576) (4154619/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4049/1024) (8443/1048576) (by norm_num) hx29
  have hc29 : (-3467624363/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3409055119/5000000000) := cos_encl2 _ (4049/1024) (isub (-3467624363/5000000000) (-3409055119/5000000000) (imul_py (-6876790943/10000000000) (-6876568021/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-58457783/10000000000) (58457783/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7315518861/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3602270713/5000000000) := sin_encl2 _ (4049/1024) (iadd (-7315518861/10000000000) (-3602270713/5000000000) (imul_py (-3630073909/5000000000) (-7259912469/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-55371043/10000000000) (55371043/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-317753963/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-77076099/625000000) := imul_px (-317753963/2500000000) (-77076099/625000000) hp29 hc29 (by norm_num)
  have hi29 : (-268141513/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-260622573/2000000000) := imul_px (-268141513/2000000000) (-260622573/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-750086519/200000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-1140049257/312500000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (19725599559/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2599355349/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp212 rp213 h1 h2
  have hx30 : (4179187/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4196109/1048576) := imul_nn (4179187/1048576) (4196109/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8179/2048) (8461/1048576) (by norm_num) hx30
  have hc30 : (-1329014817/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3261699203/5000000000) := cos_encl2 _ (8179/2048) (isub (-1329014817/2000000000) (-3261699203/5000000000) (imul_py (-3292171711/5000000000) (-6584129069/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-60730663/10000000000) (60730663/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3789755517/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7473007373/10000000000) := sin_encl2 _ (8179/2048) (iadd (-3789755517/5000000000) (-7473007373/10000000000) (imul_py (-3763190857/5000000000) (-7526136693/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-1328233/250000000) (1328233/250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-239441549/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1159772749/10000000000) := imul_px (-239441549/2000000000) (-1159772749/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1365560293/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1328600487/10000000000) := imul_px (-1365560293/10000000000) (-1328600487/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-7740306739/2000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37641348973/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (9180019633/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3893248461/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp214 rp215 h1 h2
  have hx31 : (4219629/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4236563/1048576) := imul_nn (4219629/1048576) (4236563/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4129/1024) (8467/1048576) (by norm_num) hx31
  have hc31 : (-3175985981/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6226209153/10000000000) := cos_encl2 _ (4129/1024) (isub (-3175985981/5000000000) (-6226209153/10000000000) (imul_py (-251567723/400000000) (-157224701/250000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-62778887/10000000000) (62778887/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7825489541/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7723668621/10000000000) := sin_encl2 _ (4129/1024) (iadd (-7825489541/10000000000) (-7723668621/10000000000) (imul_py (-7774705813/10000000000) (-7774452349/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-3173983/625000000) (3173983/625000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-281411887/2500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-544328707/5000000000) := imul_px (-281411887/2500000000) (-544328707/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-173346623/1250000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-675244671/5000000000) := imul_px (-173346623/1250000000) (-675244671/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-39827181243/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38730006387/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (8486633141/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (18115752963/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp216 rp217 h1 h2
  have hx32 : (1064571/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1068933/262144) := imul_nn (1064571/262144) (1068933/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4167/1024) (2181/262144) (by norm_num) hx32
  have hc32 : (-606299607/1000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1185925227/2000000000) := cos_encl2 _ (4167/1024) (isub (-606299607/1000000000) (-1185925227/2000000000) (imul_py (-5996414871/10000000000) (-2998103667/5000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-66581199/10000000000) (66581199/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-4026288447/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3976260659/5000000000) := sin_encl2 _ (4167/1024) (iadd (-4026288447/5000000000) (-3976260659/5000000000) (imul_py (-8002687593/10000000000) (-8002410619/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-49889301/10000000000) (49889301/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-10573849/100000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-255054493/2500000000) := imul_px (-10573849/100000000) (-255054493/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-280873453/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1368265889/10000000000) := imul_px (-280873453/2000000000) (-1368265889/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40884566143/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-39750224359/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (15568899017/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (8373743537/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp218 rp219 h1 h2
  have hx33 : (4296097/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4313695/1048576) := imul_nn (4296097/1048576) (4313695/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (1051/256) (8799/1048576) (by norm_num) hx33
  have hc33 : (-5772331709/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1408568973/2500000000) := cos_encl2 _ (1051/256) (isub (-5772331709/10000000000) (-1408568973/2500000000) (imul_py (-5703404203/10000000000) (-2851601699/5000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-34463753/5000000000) (34463753/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8261943711/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8165935643/10000000000) := sin_encl2 _ (1051/256) (iadd (-8261943711/10000000000) (-8165935643/10000000000) (imul_py (-8214084277/10000000000) (-8213795077/10000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-23929717/5000000000) (23929717/5000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-39648159/400000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-190874263/2000000000) := imul_px (-39648159/400000000) (-190874263/2000000000) hp33 hc33 (by norm_num)
  have hi33 : (-709355583/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1383200767/10000000000) := imul_px (-709355583/5000000000) (-1383200767/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-20937885059/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-20352297837/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (14150187851/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (15364286307/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp220 rp221 h1 h2
  have hx34 : (4332995/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4350525/1048576) := imul_nn (4332995/1048576) (4350525/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (265/64) (8765/1048576) (by norm_num) hx34
  have hc34 : (-2740728751/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2670339779/5000000000) := cos_encl2 _ (265/64) (isub (-2740728751/5000000000) (-2670339779/5000000000) (imul_py (-5411163053/10000000000) (-5410974007/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-70294449/10000000000) (70294449/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4227354663/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2090988047/2500000000) := sin_encl2 _ (265/64) (iadd (-4227354663/5000000000) (-2090988047/2500000000) (imul_py (-1681895531/2000000000) (-8409183859/10000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-45231671/10000000000) (45231671/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-463601279/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-891029199/10000000000) := imul_px (-463601279/5000000000) (-891029199/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1430135709/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1395426469/10000000000) := imul_px (-1430135709/10000000000) (-1395426469/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-10700743169/2500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41595624873/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (6360026071/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (6984429919/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp222 rp223 h1 h2
  have hx35 : (4368811/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4386389/1048576) := imul_nn (4368811/1048576) (4386389/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4275/1024) (8789/1048576) (by norm_num) hx35
  have hc35 : (-5192620899/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1262112409/2500000000) := cos_encl2 _ (4275/1024) (isub (-5192620899/10000000000) (-1262112409/2500000000) (imul_py (-2560312603/5000000000) (-5120445329/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-71995693/10000000000) (71995693/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-345296083/400000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1709251957/2000000000) := sin_encl2 _ (4275/1024) (iadd (-345296083/400000000) (-1709251957/2000000000) (imul_py (-1717896359/2000000000) (-1717836013/2000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-1073007/250000000) (1073007/250000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-432804193/5000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-829966531/10000000000) := imul_px (-432804193/5000000000) (-829966531/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1439018901/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1405007497/10000000000) := imul_px (-1439018901/10000000000) (-1405007497/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-21834290531/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10606397851/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (11281033241/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (12563852341/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp224 rp225 h1 h2
  have hx36 : (1100857/262144) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (1105351/262144) := imul_nn (1100857/262144) (1105351/262144) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4309/1024) (2247/262144) (by norm_num) hx36
  have hc36 : (-2453849969/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-14866993/31250000) := cos_encl2 _ (4309/1024) (isub (-2453849969/5000000000) (-14866993/31250000) (imul_py (-4832657617/10000000000) (-4832480081/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-75042321/10000000000) (75042321/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8796160753/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4356495839/5000000000) := sin_encl2 _ (4309/1024) (iadd (-8796160753/10000000000) (-4356495839/5000000000) (imul_py (-350189481/400000000) (-4377207703/5000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-2588983/625000000) (2588983/625000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-403290323/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-771015139/10000000000) := imul_px (-403290323/5000000000) (-771015139/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1445649309/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-176509101/1250000000) := imul_px (-1445649309/10000000000) (-176509101/1250000000) hp36 hs36 (by norm_num)
  have hS36 : (-11118790427/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-43196606543/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (2458845983/2500000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (11151779533/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp226 rp227 h1 h2
  have hx37 : (4437095/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4455321/1048576) := imul_nn (4437095/1048576) (4455321/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2171/512) (9113/1048576) (by norm_num) hx37
  have hc37 : (-4625461843/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4470490609/10000000000) := cos_encl2 _ (2171/512) (isub (-4625461843/10000000000) (-4470490609/10000000000) (imul_py (-2274031053/5000000000) (-2273945173/5000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-77399737/10000000000) (77399737/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-559089421/625000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4433020747/5000000000) := sin_encl2 _ (2171/512) (iadd (-559089421/625000000) (-4433020747/5000000000) (imul_py (-8905904283/10000000000) (-8905567947/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-39526453/10000000000) (39526453/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-374885727/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-714500279/10000000000) := imul_px (-374885727/5000000000) (-714500279/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1450023551/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1417023247/10000000000) := imul_px (-1450023551/10000000000) (-1417023247/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-22612466581/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-21955553411/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (8385360381/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (4867378143/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp228 rp229 h1 h2
  have hx38 : (4469865/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4488087/1048576) := imul_nn (4469865/1048576) (4488087/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2187/512) (9111/1048576) (by norm_num) hx38
  have hc38 : (-2173078519/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-837767309/2000000000) := cos_encl2 _ (2187/512) (isub (-2173078519/5000000000) (-837767309/2000000000) (imul_py (-213378867/500000000) (-4267416243/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-39289849/5000000000) (39289849/5000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9080740527/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1801247561/2000000000) := sin_encl2 _ (2187/512) (iadd (-9080740527/10000000000) (-1801247561/2000000000) (imul_py (-452182993/500000000) (-1130414809/1250000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-37080667/10000000000) (37080667/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-695093031/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-660479163/10000000000) := imul_px (-695093031/10000000000) (-660479163/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-363077047/2500000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-710033961/5000000000) := imul_px (-363077047/2500000000) (-710033961/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-45920026193/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-8914317197/2000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (6933052193/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (2078672091/2500000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp230 rp231 h1 h2
  have hx39 : (281353/65536) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (282487/65536) := imul_nn (281353/65536) (282487/65536) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4405/1024) (567/65536) (by norm_num) hx39
  have hc39 : (-1017801531/2500000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3912406589/10000000000) := cos_encl2 _ (4405/1024) (isub (-1017801531/2500000000) (-3912406589/10000000000) (imul_py (-1995940529/5000000000) (-798346331/2000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-39662533/5000000000) (39662533/5000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9203227199/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4566905333/5000000000) := sin_encl2 _ (4405/1024) (iadd (-9203227199/10000000000) (-4566905333/5000000000) (imul_py (-2292172627/2500000000) (-9168347357/10000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-34536691/10000000000) (34536691/10000000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-642652373/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-608808987/10000000000) := imul_px (-642652373/10000000000) (-608808987/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1452757639/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-177663859/1250000000) := imul_px (-1452757639/10000000000) (-177663859/1250000000) hp39 hs39 (by norm_num)
  have hS39 : (-23281339283/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-11295098743/2500000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (2740147277/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (1723344373/2500000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp232 rp233 h1 h2
  have hx40 : (4532877/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4551027/1048576) := imul_nn (4532877/1048576) (4551027/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8871/2048) (9075/1048576) (by norm_num) hx40
  have hc40 : (-949351237/2500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3636575797/10000000000) := cos_encl2 _ (8871/2048) (isub (-949351237/2500000000) (-3636575797/10000000000) (imul_py (-3717059977/10000000000) (-58076887/156250000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-80344971/10000000000) (80344971/10000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-186313493/200000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4625493839/5000000000) := sin_encl2 _ (8871/2048) (iadd (-186313493/200000000) (-4625493839/5000000000) (imul_py (-9283505003/10000000000) (-371326293/400000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-32169647/10000000000) (32169647/10000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-36989577/625000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-6983227/125000000) := imul_px (-36989577/625000000) (-6983227/125000000) hp40 hc40 (by norm_num)
  have hi40 : (-145186671/1000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1421155517/10000000000) := imul_px (-145186671/1000000000) (-1421155517/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-23577255899/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-11434763283/2500000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1007106961/2500000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (218888879/400000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp234 rp235 h1 h2
  have hx41 : (4562829/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4581491/1048576) := imul_nn (4562829/1048576) (4581491/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4465/1024) (9331/1048576) (by norm_num) hx41
  have hc41 : (-22072749/62500000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-3364443421/10000000000) := cos_encl2 _ (4465/1024) (isub (-22072749/62500000) (-3364443421/10000000000) (imul_py (-3448109893/10000000000) (-430996671/1250000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-83529947/10000000000) (83529947/10000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9417405193/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4677832951/5000000000) := sin_encl2 _ (4465/1024) (iadd (-9417405193/10000000000) (-4677832951/5000000000) (imul_py (-293335043/312500000) (-9386349719/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-30683817/10000000000) (30683817/10000000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-543606827/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-510412203/10000000000) := imul_px (-543606827/10000000000) (-510412203/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-289914373/2000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-354831799/2500000000) := imul_px (-289914373/2000000000) (-354831799/2500000000) hp41 hs41 (by norm_num)
  have hS41 : (-381584949/80000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-9249893067/2000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (2578855979/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (4052894779/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp236 rp237 h1 h2
  have hx42 : (1148123/262144) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (1152805/262144) := imul_nn (1148123/262144) (1152805/262144) hT hL42 (by norm_num)
  have hd42 := dtrig _ (2247/512) (2341/262144) (by norm_num) hx42
  have hc42 : (-12756217/39062500) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3096137359/10000000000) := cos_encl2 _ (2247/512) (isub (-12756217/39062500) (-3096137359/10000000000) (imul_py (-25447423/80000000) (-795200259/2500000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-84663677/10000000000) (84663677/10000000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9509002203/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9451811483/10000000000) := sin_encl2 _ (2247/512) (iadd (-9509002203/10000000000) (-9451811483/10000000000) (imul_py (-474029793/500000000) (-4740108913/5000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-28406343/10000000000) (28406343/10000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-496588729/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-92799031/2000000000) := imul_px (-496588729/10000000000) (-92799031/2000000000) hp42 hc42 (by norm_num)
  have hi42 : (-361501373/2500000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-354118231/2500000000) := imul_px (-361501373/2500000000) (-354118231/2500000000) hp42 hs42 (by norm_num)
  have hS42 : (-24097353677/5000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-4671346049/1000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (1132850487/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (527284371/2000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp238 rp239 h1 h2
  have hx43 : (2310881/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2320159/524288) := imul_nn (2310881/524288) (2320159/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9045/2048) (4639/524288) (by norm_num) hx43
  have hc43 : (-3000502643/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2831114753/10000000000) := cos_encl2 _ (9045/2048) (isub (-3000502643/10000000000) (-2831114753/10000000000) (imul_py (-291586577/1000000000) (-1457875813/5000000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-84636873/10000000000) (84636873/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9591244549/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4769634917/5000000000) := sin_encl2 _ (9045/2048) (iadd (-9591244549/10000000000) (-4769634917/5000000000) (imul_py (-9565444413/10000000000) (-956506997/1000000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-3225017/1250000000) (3225017/1250000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-450899259/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-26202419/625000000) := imul_px (-450899259/10000000000) (-26202419/625000000) hp43 hc43 (by norm_num)
  have hi43 : (-360330049/2500000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1412599443/10000000000) := imul_px (-360330049/2500000000) (-1412599443/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-48645606613/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-23566349597/5000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-308469709/10000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (305955603/2500000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp240 rp241 h1 h2
  have hx44 : (4649787/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4668613/1048576) := imul_nn (4649787/1048576) (4668613/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (2275/512) (9413/1048576) (by norm_num) hx44
  have hc44 : (-2744501027/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-2571313339/10000000000) := cos_encl2 _ (2275/512) (isub (-2744501027/10000000000) (-2571313339/10000000000) (imul_py (-664490183/2500000000) (-1328926817/5000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-17308059/2000000000) (17308059/2000000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9664153119/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4808021997/5000000000) := sin_encl2 _ (2275/512) (iadd (-9664153119/10000000000) (-4808021997/5000000000) (imul_py (-4820146387/5000000000) (-9639904339/10000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-4772069/2000000000) (4772069/2000000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-20383919/500000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-376347177/10000000000) := imul_px (-20383919/500000000) (-376347177/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-358887303/2500000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1407440689/10000000000) := imul_px (-358887303/2500000000) (-1407440689/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-49053284993/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-47509046371/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-1744018921/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-183618277/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (308011/2097152) := rpow_mid 45 (by norm_num) rp242 rp243 h1 h2
  have hx45 : (2338679/524288) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (2348169/524288) := imul_nn (2338679/524288) (2348169/524288) hT hL45 (by norm_num)
  have hd45 := dtrig _ (4577/1024) (4745/524288) (by norm_num) hx45
  have hc45 : (-2490730971/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-2314928389/10000000000) := cos_encl2 _ (4577/1024) (isub (-2490730971/10000000000) (-2314928389/10000000000) (imul_py (-480575777/2000000000) (-96111219/400000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-43926043/5000000000) (43926043/5000000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-1945752727/2000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-9684872203/10000000000) := sin_encl2 _ (4577/1024) (iadd (-1945752727/2000000000) (-9684872203/10000000000) (imul_py (-9707016693/10000000000) (-1941323829/2000000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-10873471/5000000000) (10873471/5000000000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-365816373/10000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-334977153/10000000000) := imul_px (-365816373/10000000000) (-334977153/10000000000) hp45 hc45 (by norm_num)
  have hi45 : (-1428874119/10000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-700715179/5000000000) := imul_px (-1428874119/10000000000) (-700715179/5000000000) hp45 hs45 (by norm_num)
  have hS45 : (-24709550683/5000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-11961005881/2500000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-39661163/125000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-317009727/2000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (609237/4194304) := rpow_mid 46 (by norm_num) rp244 rp245 h1 h2
  have hx46 : (2352257/524288) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (2361727/524288) := imul_nn (2352257/524288) (2361727/524288) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9207/2048) (4735/524288) (by norm_num) hx46
  have hc46 : (-559773623/2500000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1031304263/5000000000) := cos_encl2 _ (9207/2048) (isub (-559773623/2500000000) (-1031304263/5000000000) (imul_py (-2150895369/10000000000) (-2150807649/10000000000) pt132.1 hd46.1 (by norm_num)) (imul_nx (-88199123/10000000000) (88199123/10000000000) pt132.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-9785368703/10000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9746119679/10000000000) := sin_encl2 _ (9207/2048) (iadd (-9785368703/10000000000) (-9746119679/10000000000) (imul_py (-976594333/1000000000) (-2441386263/2500000000) pt132.2 hd46.1 (by norm_num)) (imul_nx (-19425373/10000000000) (19425373/10000000000) pt132.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-325236133/10000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-59030587/2000000000) := imul_px (-325236133/10000000000) (-59030587/2000000000) hp46 hc46 (by norm_num)
  have hi46 : (-1421358269/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-278927949/2000000000) := imul_px (-1421358269/10000000000) (-278927949/2000000000) hp46 hs46 (by norm_num)
  have hS46 : (-49744337499/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-48139176459/10000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-4594251309/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-148984419/500000000) := SI_step 45 hI45 hi46 (by norm_num)
  have e1 := imul_nx (23693500913/10000000000) (6169463733/2500000000) hM hS46 (by norm_num)
  have e2 := imul_px (-2702711903/5000000000) (-43647779/125000000) hT hI46 (by norm_num)
  have e3 := icmul (-7480431059/5000000000) (-1357703501/1000000000) (((46:ℕ)):ℝ) (by positivity) hr46 (by norm_num)
  have hPR : (3327214989/10000000000) ≤ PRe 46 σ t ∧ PRe 46 σ t ≤ (3804498801/5000000000) := iadd (3327214989/10000000000) (3804498801/5000000000) (iadd (18288077107/10000000000) (5296508153/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-58527322089/10000000000) (-14103274353/2500000000) hT hS46 (by norm_num)
  have f2 := imul_nx (733282687/5000000000) (2279179361/10000000000) hM hI46 (by norm_num)
  have f3 := icmul (-32691240187/5000000000) (-6415342827/1000000000) (((46:ℕ)):ℝ) (by positivity) hi46 (by norm_num)
  have hPI : (167346341/500000000) ≤ PIm 46 σ t ∧ PIm 46 σ t ≤ (1875704397/2500000000) := isub (167346341/500000000) (1875704397/2500000000) (isub (-1216130029/200000000) (-28939831393/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3327214989/10000000000)^2 ≤ PRe 46 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (167346341/500000000)^2 ≤ PIm 46 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 46 σ t (129/256) (65/128) (753/640) (609237/4194304) (3327214989/10000000000) (167346341/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp46.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨53, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt246.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt246.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt246.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt246.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2407465589/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4847099413/10000000000) := imul_nn (2407465589/5000000000) (4847099413/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2567224243/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (258314959/500000000) := imul_nn (2567224243/5000000000) (258314959/500000000) hp2 hs2 (by norm_num)
  have hS2 : (7407465589/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14847099413/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2567224243/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (258314959/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt247.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt247.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt247.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt247.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (96895453/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (39706743/250000000) := imul_nn (96895453/625000000) (39706743/250000000) hp3 hc3 (by norm_num)
  have hi3 : (5526972217/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5559618879/10000000000) := imul_nn (5526972217/10000000000) (5559618879/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8182629213/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16435369133/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10661420703/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10725918059/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt248.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt248.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt248.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt248.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-333576461/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-299181179/10000000000) := imul_px (-333576461/10000000000) (-299181179/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1240479017/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (199638859/400000000) := imul_nn (1240479017/2500000000) (199638859/400000000) hp4 hs4 (by norm_num)
  have hS4 : (3206336393/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8068093977/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15623336771/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7858444767/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt249.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt249.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt249.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt249.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1451380961/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1409807183/10000000000) := imul_px (-1451380961/10000000000) (-1409807183/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4203561971/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (424117609/1000000000) := imul_nn (4203561971/10000000000) (424117609/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (3645075251/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14726380771/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9913449371/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2494758203/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt250.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt250.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt250.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt250.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2118964649/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2074904551/10000000000) := imul_px (-2118964649/10000000000) (-2074904551/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3465178797/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (701454807/2000000000) := imul_nn (3465178797/10000000000) (701454807/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2492267271/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (632573811/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23292077539/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23465339659/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt251.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt251.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt251.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt251.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2514385853/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2469098159/10000000000) := imul_px (-2514385853/10000000000) (-2469098159/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (700158947/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1422678457/5000000000) := imul_nn (700158947/2500000000) (1422678457/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (4973475251/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10182378061/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26092713327/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26310696573/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt252.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt252.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt252.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt252.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1369161827/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-538702031/2000000000) := imul_px (-1369161827/5000000000) (-538702031/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (1109186327/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2264135183/10000000000) := imul_nn (1109186327/5000000000) (2264135183/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (225269589/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3744433953/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28311085981/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7143707939/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt253.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt253.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt253.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt253.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-569712083/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-175394461/625000000) := imul_px (-569712083/2000000000) (-175394461/625000000) hp9 hc9 (by norm_num)
  have hi9 : (1716399561/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (220065701/1250000000) := imul_nn (1716399561/10000000000) (220065701/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (4360066433/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (468255653/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15013742771/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7583839341/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt254.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt254.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt254.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt254.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-360667163/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-56899603/200000000) := imul_px (-360667163/1250000000) (-56899603/200000000) hp10 hc10 (by norm_num)
  have hi10 : (1282664913/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (331588861/2500000000) := imul_nn (1282664913/10000000000) (331588861/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1474729129/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (91878819/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6262030091/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3957714101/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt255.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt255.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt255.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt255.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2872290109/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-708657159/2500000000) := imul_px (-2872290109/10000000000) (-708657159/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (113573747/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (950720059/10000000000) := imul_nn (113573747/1250000000) (950720059/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-69878049/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-31157883/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32218740431/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32612432867/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt256.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt256.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt256.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt256.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1412924561/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-697808763/2500000000) := imul_px (-1412924561/5000000000) (-697808763/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (584393271/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (124838991/2000000000) := imul_nn (584393271/10000000000) (124838991/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2111705051/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-947071827/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16401566851/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16618313911/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt257.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt257.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt257.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt257.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2756311333/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-681211163/2500000000) := imul_px (-2756311333/10000000000) (-681211163/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (305703617/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (8560131/250000000) := imul_nn (305703617/10000000000) (8560131/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1395944287/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-162828299/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33108837319/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16789516531/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt258.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt258.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt258.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt258.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-106876019/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2643431813/10000000000) := imul_px (-106876019/400000000) (-2643431813/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (31676053/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (19547171/2000000000) := imul_nn (31676053/5000000000) (19547171/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-965162191/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9156563773/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1326887577/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33676768917/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt259.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt259.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt259.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt259.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1289756549/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-318828319/1250000000) := imul_px (-1289756549/5000000000) (-318828319/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-14785017/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-56555357/5000000000) := imul_px (-14785017/1000000000) (-56555357/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-382222969/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-468287613/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (6604867851/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33563658203/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt260.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt260.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt260.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt260.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-124097877/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1225527229/5000000000) := imul_px (-124097877/500000000) (-1225527229/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-1664181/50000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-37128581/1250000000) := imul_px (-1664181/50000000) (-37128581/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-3678273137/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-14158244783/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6538300611/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6653325911/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt261.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt261.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt261.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt261.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2380911933/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1174066183/5000000000) := imul_px (-2380911933/10000000000) (-1174066183/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-123801211/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-11434693/250000000) := imul_px (-123801211/2500000000) (-11434693/250000000) hp17 hs17 (by norm_num)
  have hS17 : (-17094004481/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-16506377149/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32196298211/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6561848367/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt262.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt262.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt262.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt262.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2278398771/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2244165223/10000000000) := imul_px (-2278398771/10000000000) (-2244165223/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-9934769/156250000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-298568059/5000000000) := imul_px (-9934769/156250000) (-298568059/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4843100813/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-4687635593/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (6312094599/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32212105717/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt263.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt263.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt263.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt263.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2175813517/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2140706847/10000000000) := imul_px (-2175813517/10000000000) (-2140706847/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-757572587/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-179789977/2500000000) := imul_px (-757572587/10000000000) (-179789977/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-21548216769/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-20891249219/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3850362551/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (31492945809/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt264.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt264.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt264.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt264.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-518512919/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-254747443/1250000000) := imul_px (-518512919/2500000000) (-254747443/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-216263739/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-413028567/5000000000) := imul_px (-216263739/2500000000) (-413028567/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4724453689/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-22929228763/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7484461363/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1226675547/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3756073/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3771351/1048576) := imul_nn (3756073/1048576) (3771351/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7351/2048) (7639/1048576) (by norm_num) hx21
  have hc21 : (-9045720383/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8982399341/10000000000) := cos_encl2 _ (7351/2048) (isub (-9045720383/10000000000) (-8982399341/10000000000) (imul_py (-1802835893/2000000000) (-9013940259/10000000000) pt265.1 hd21.1 (by norm_num)) (imul_nx (-15770459/5000000000) (15770459/5000000000) pt265.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-439516917/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4263715553/10000000000) := sin_encl2 _ (7351/2048) (iadd (-439516917/1000000000) (-4263715553/10000000000) (imul_py (-4329499807/10000000000) (-1082346229/2500000000) pt265.2 hd21.1 (by norm_num)) (imul_nx (-65669363/10000000000) (65669363/10000000000) pt265.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1973939269/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1936945931/10000000000) := imul_px (-1973939269/10000000000) (-1936945931/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-7493009/78125000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-919418763/10000000000) := imul_px (-7493009/78125000) (-919418763/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-12798103857/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-12433087347/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (289787403/100000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (3718433739/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (953363/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (957165/262144) := imul_nn (953363/262144) (957165/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7463/2048) (1901/262144) (by norm_num) hx22
  have hc22 : (-4399487187/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4364449441/5000000000) := cos_encl2 _ (7463/2048) (isub (-4399487187/5000000000) (-4364449441/5000000000) (imul_py (-8764051849/10000000000) (-8763821407/10000000000) pt266.1 hd22.1 (by norm_num)) (imul_nx (-1396901/400000000) (1396901/400000000) pt266.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1219824783/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-148501977/312500000) := sin_encl2 _ (7463/2048) (iadd (-1219824783/2500000000) (-148501977/312500000) (imul_py (-4815744511/10000000000) (-963123577/2000000000) pt266.2 hd22.1 (by norm_num)) (imul_nx (-63554621/10000000000) (63554621/10000000000) pt266.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1875948967/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-229833873/1250000000) := imul_px (-1875948967/10000000000) (-229833873/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-1040270807/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-500491583/5000000000) := imul_px (-1040270807/10000000000) (-500491583/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-27472156681/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13352422839/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (27938469493/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (14373243373/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3867961/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3883719/1048576) := imul_nn (3867961/1048576) (3883719/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3785/1024) (7879/1048576) (by norm_num) hx23
  have hc23 : (-4270089447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-423039433/500000000) := cos_encl2 _ (3785/1024) (isub (-4270089447/5000000000) (-423039433/500000000) (imul_py (-2125150941/2500000000) (-850036379/1000000000) pt267.1 hd23.1 (by norm_num)) (imul_nx (-3957513/1000000000) (3957513/1000000000) pt267.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-213229043/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1300707579/2500000000) := sin_encl2 _ (3785/1024) (iadd (-213229043/400000000) (-1300707579/2500000000) (imul_py (-2633426269/5000000000) (-5266703853/10000000000) pt267.2 hd23.1 (by norm_num)) (imul_nx (-63873537/10000000000) (63873537/10000000000) pt267.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-89037587/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1742718979/10000000000) := imul_px (-89037587/500000000) (-1742718979/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-555767031/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-214331583/2000000000) := imul_px (-555767031/5000000000) (-214331583/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-29252908421/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-28447564657/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (26826935431/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (27674828831/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3920717/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3936435/1048576) := imul_nn (3920717/1048576) (3936435/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7673/2048) (7859/1048576) (by norm_num) hx24
  have hc24 : (-8267709037/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1022777841/1250000000) := cos_encl2 _ (7673/2048) (isub (-8267709037/10000000000) (-1022777841/1250000000) (imul_py (-514067587/625000000) (-8224850373/10000000000) pt268.1 hd24.1 (by norm_num)) (imul_nx (-8525529/2000000000) (8525529/2000000000) pt268.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-229967191/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2812863633/5000000000) := sin_encl2 _ (7673/2048) (iadd (-229967191/400000000) (-2812863633/5000000000) (imul_py (-2843766697/5000000000) (-5687373647/10000000000) pt268.2 hd24.1 (by norm_num)) (imul_nx (-61646381/10000000000) (61646381/10000000000) pt268.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-210955011/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1649582069/10000000000) := imul_px (-210955011/1250000000) (-1649582069/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-9168337/78125000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-567089111/5000000000) := imul_px (-9168337/78125000) (-567089111/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-30940548509/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-15048573363/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (5130677659/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (26540650609/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (496397/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (498419/131072) := imul_nn (496397/131072) (498419/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1943/512) (1011/131072) (by norm_num) hx25
  have hc25 : (-499220627/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7893525571/10000000000) := cos_encl2 _ (1943/512) (isub (-499220627/625000000) (-7893525571/10000000000) (imul_py (-794064591/1000000000) (-7940409693/10000000000) pt269.1 hd25.1 (by norm_num)) (imul_nx (-23442061/5000000000) (23442061/5000000000) pt269.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-613958259/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3008452159/5000000000) := sin_encl2 _ (1943/512) (iadd (-613958259/1000000000) (-3008452159/5000000000) (imul_py (-6078333863/10000000000) (-1215630609/2000000000) pt269.2 hd25.1 (by norm_num)) (imul_nx (-61248727/10000000000) (61248727/10000000000) pt269.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-79875367/500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1558977811/10000000000) := imul_px (-79875367/500000000) (-1558977811/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1227917543/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-594171783/5000000000) := imul_px (-1227917543/10000000000) (-594171783/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-32538055849/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-31656124537/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (763295961/312500000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (25352307043/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (2009603/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2017789/524288) := imul_nn (2009603/524288) (2017789/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3933/1024) (4093/524288) (by norm_num) hx26
  have hc26 : (-120369401/156250000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7602915413/10000000000) := cos_encl2 _ (3933/1024) (isub (-120369401/156250000) (-7602915413/10000000000) (imul_py (-153067903/200000000) (-7653161927/10000000000) pt270.1 hd26.1 (by norm_num)) (imul_nx (-25123257/5000000000) (25123257/5000000000) pt270.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6496016119/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-797040409/1250000000) := sin_encl2 _ (3933/1024) (iadd (-6496016119/10000000000) (-797040409/1250000000) (imul_py (-3218133881/5000000000) (-6436071629/10000000000) pt270.2 hd26.1 (by norm_num)) (imul_nx (-59748357/10000000000) (59748357/10000000000) pt270.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1510809459/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-147219677/1000000000) := imul_px (-1510809459/10000000000) (-147219677/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1273974443/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1234684593/10000000000) := imul_px (-1273974443/10000000000) (-1234684593/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-8512216327/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-33128321307/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (23151496309/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (482352449/200000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1016411/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1020581/262144) := imul_nn (1016411/262144) (1020581/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7957/2048) (2085/262144) (by norm_num) hx27
  have hc27 : (-7413793907/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7305870823/10000000000) := cos_encl2 _ (7957/2048) (isub (-7413793907/10000000000) (-7305870823/10000000000) (imul_py (-1839987191/2500000000) (-3679857983/5000000000) pt271.1 hd27.1 (by norm_num)) (imul_nx (-53845143/10000000000) (53845143/10000000000) pt271.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3414204737/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3355559259/5000000000) := sin_encl2 _ (7957/2048) (iadd (-3414204737/5000000000) (-3355559259/5000000000) (imul_py (-6769871063/10000000000) (-6769656929/10000000000) pt271.2 hd27.1 (by norm_num)) (imul_nx (-58538411/10000000000) (58538411/10000000000) pt271.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1426786309/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1388028781/10000000000) := imul_px (-1426786309/10000000000) (-1388028781/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1314128943/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1275032899/10000000000) := imul_px (-1314128943/10000000000) (-1275032899/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-35475651617/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-4314543761/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (10918683683/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (22842589551/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (2055355/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2063685/524288) := imul_nn (2055355/524288) (2063685/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8045/2048) (4165/524288) (by norm_num) hx28
  have hc28 : (-1423718901/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7005886707/10000000000) := cos_encl2 _ (8045/2048) (isub (-1423718901/2000000000) (-7005886707/10000000000) (imul_py (-7062352031/10000000000) (-7062129181/10000000000) pt272.1 hd28.1 (by norm_num)) (imul_nx (-28121237/5000000000) (28121237/5000000000) pt272.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1427175389/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7023445383/10000000000) := sin_encl2 _ (8045/2048) (iadd (-1427175389/2000000000) (-7023445383/10000000000) (imul_py (-110621451/156250000) (-884943683/1250000000) pt272.2 hd28.1 (by norm_num)) (imul_nx (-56104081/10000000000) (56104081/10000000000) pt272.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1345288843/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-653432607/5000000000) := imul_px (-1345288843/10000000000) (-653432607/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-33713873/250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1310140577/10000000000) := imul_px (-33713873/250000000) (-1310140577/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-1841047023/500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17911607651/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (10244406223/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (10766224487/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (1038571/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1042709/262144) := imul_nn (1038571/262144) (1042709/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4065/1024) (2069/262144) (by norm_num) hx29
  have hc29 : (-136413177/200000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6704163147/10000000000) := cos_encl2 _ (4065/1024) (isub (-136413177/200000000) (-6704163147/10000000000) (imul_py (-3381258157/5000000000) (-6762305683/10000000000) pt273.1 hd29.1 (by norm_num)) (imul_nx (-7267817/1250000000) (7267817/1250000000) pt273.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7420080969/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7313103729/10000000000) := sin_encl2 _ (4065/1024) (iadd (-7420080969/10000000000) (-7313103729/10000000000) (imul_py (-3683353537/5000000000) (-920809703/1250000000) pt273.2 hd29.1 (by norm_num)) (imul_nx (-10674779/2000000000) (10674779/2000000000) pt273.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1266565447/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-614331519/5000000000) := imul_px (-1266565447/10000000000) (-614331519/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1377875419/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-670131383/5000000000) := imul_px (-1377875419/10000000000) (-670131383/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-38087505907/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-1852593917/500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (19110937027/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (631005819/312500000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (1049027/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1053245/262144) := imul_nn (1049027/262144) (1053245/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (2053/512) (2109/262144) (by norm_num) hx30
  have hc30 : (-1630904023/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3200306597/5000000000) := cos_encl2 _ (2053/512) (isub (-1630904023/2500000000) (-3200306597/5000000000) (imul_py (-6462219211/10000000000) (-258480403/400000000) pt274.1 hd30.1 (by norm_num)) (imul_nx (-61396881/10000000000) (61396881/10000000000) pt274.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7683485279/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1515851731/2000000000) := sin_encl2 _ (2053/512) (iadd (-7683485279/10000000000) (-1515851731/2000000000) (imul_py (-1526299091/2000000000) (-7631248479/10000000000) pt274.2 hd30.1 (by norm_num)) (imul_nx (-812341/156250000) (812341/156250000) pt274.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1191044849/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-230632523/2000000000) := imul_px (-1191044849/10000000000) (-230632523/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1402807191/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1365512563/10000000000) := imul_px (-1402807191/10000000000) (-1365512563/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-9819637689/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-7641008191/2000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (4427032459/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3765334729/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4236543/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4253441/1048576) := imul_nn (4236543/1048576) (4253441/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8291/2048) (8449/1048576) (by norm_num) hx31
  have hc31 : (-6226559847/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3049726077/5000000000) := cos_encl2 _ (8291/2048) (isub (-6226559847/10000000000) (-3049726077/5000000000) (imul_py (-1540776509/2500000000) (-1232581193/2000000000) pt275.1 hd31.1 (by norm_num)) (imul_nx (-63453811/10000000000) (63453811/10000000000) pt275.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1981172873/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-782511623/1000000000) := sin_encl2 _ (8291/2048) (iadd (-1981172873/2500000000) (-782511623/1000000000) (imul_py (-7875031683/10000000000) (-7874776039/10000000000) pt275.2 hd31.1 (by norm_num)) (imul_nx (-49659809/10000000000) (49659809/10000000000) pt275.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-279580981/2500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-540448057/5000000000) := imul_px (-279580981/2500000000) (-540448057/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1423317579/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-86669031/625000000) := imul_px (-1423317579/10000000000) (-86669031/625000000) hp31 hs31 (by norm_num)
  have hS31 : (-1009921867/250000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-39285937069/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (16284812257/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (17439969149/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4275731/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4293101/1048576) := imul_nn (4275731/1048576) (4293101/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (523/128) (8685/1048576) (by norm_num) hx32
  have hc32 : (-5929836451/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2897718757/5000000000) := cos_encl2 _ (523/128) (isub (-5929836451/10000000000) (-2897718757/5000000000) (imul_py (-5862737533/10000000000) (-366408527/625000000) pt276.1 hd32.1 (by norm_num)) (imul_nx (-33549459/5000000000) (33549459/5000000000) pt276.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1629937831/2000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8052293133/10000000000) := sin_encl2 _ (523/128) (iadd (-1629937831/2000000000) (-8052293133/10000000000) (imul_py (-2025282521/2500000000) (-2025213051/2500000000) pt276.2 hd32.1 (by norm_num)) (imul_nx (-48559071/10000000000) (48559071/10000000000) pt276.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1048257669/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1010721031/10000000000) := imul_px (-1048257669/10000000000) (-1010721031/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-288135237/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1404315377/10000000000) := imul_px (-288135237/2000000000) (-1404315377/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-41445132349/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-402966581/100000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (1855517009/1250000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (4008913443/2500000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (2156847/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2165457/524288) := imul_nn (2156847/524288) (2165457/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4221/1024) (4305/524288) (by norm_num) hx33
  have hc33 : (-1126894599/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5497855133/10000000000) := cos_encl2 _ (4221/1024) (isub (-1126894599/2000000000) (-5497855133/10000000000) (imul_py (-173945559/312500000) (-34787939/62500000) pt277.1 hd33.1 (by norm_num)) (imul_nx (-68215107/10000000000) (68215107/10000000000) pt277.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4176669363/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8261648063/10000000000) := sin_encl2 _ (4221/1024) (iadd (-4176669363/5000000000) (-8261648063/10000000000) (imul_py (-4153816713/5000000000) (-8307353363/10000000000) pt277.2 hd33.1 (by norm_num)) (imul_nx (-457053/100000000) (457053/100000000) pt277.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-490418357/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-14751097/156250000) := imul_px (-490418357/5000000000) (-14751097/156250000) hp33 hc33 (by norm_num)
  have hi33 : (-1454130903/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-283731587/2000000000) := imul_px (-1454130903/10000000000) (-283731587/2000000000) hp33 hs33 (by norm_num)
  have hS33 : (-42425969063/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-10310182077/2500000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (13390005169/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (14616995837/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2175239/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2183929/524288) := imul_nn (2175239/524288) (2183929/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4257/1024) (4345/524288) (by norm_num) hx34
  have hc34 : (-1335310283/2500000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5200204509/10000000000) := cos_encl2 _ (4257/1024) (isub (-1335310283/2500000000) (-5200204509/10000000000) (imul_py (-5270813323/10000000000) (-2635316159/5000000000) pt278.1 hd34.1 (by norm_num)) (imul_nx (-70427809/10000000000) (70427809/10000000000) pt278.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8541829937/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8454175111/10000000000) := sin_encl2 _ (4257/1024) (iadd (-8541829937/10000000000) (-8454175111/10000000000) (imul_py (-8498148441/10000000000) (-8497856607/10000000000) pt278.2 hd34.1 (by norm_num)) (imul_nx (-5460187/1250000000) (5460187/1250000000) pt278.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-229003999/2500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-109953293/1250000000) := imul_px (-229003999/2500000000) (-109953293/1250000000) hp34 hc34 (by norm_num)
  have hi34 : (-732456433/5000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-178755353/1250000000) := imul_px (-732456433/5000000000) (-178755353/1250000000) hp34 hs34 (by norm_num)
  have hS34 : (-43341985059/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-10530088663/2500000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (11925092303/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (13186953013/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4386253/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4403763/1048576) := imul_nn (4386253/1048576) (4403763/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (1073/256) (8755/1048576) (by norm_num) hx35
  have hc35 : (-5049744353/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1226184189/2500000000) := cos_encl2 _ (1073/256) (isub (-5049744353/10000000000) (-1226184189/2500000000) (imul_py (-4977327301/10000000000) (-311072113/625000000) pt279.1 hd35.1 (by norm_num)) (imul_nx (-18104263/2500000000) (18104263/2500000000) pt279.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1742972481/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8631444503/10000000000) := sin_encl2 _ (1073/256) (iadd (-1742972481/2000000000) (-8631444503/10000000000) (imul_py (-1734660923/2000000000) (-8673002293/10000000000) pt279.2 hd35.1 (by norm_num)) (imul_nx (-4155779/1000000000) (4155779/1000000000) pt279.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-853563459/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-10220209/125000000) := imul_px (-853563459/10000000000) (-10220209/125000000) hp35 hc35 (by norm_num)
  have hi35 : (-1473082117/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1438856701/10000000000) := imul_px (-1473082117/10000000000) (-1438856701/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-22097774259/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10734492843/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (5226005093/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (1468512039/1250000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (34539/8192) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (34677/8192) := imul_nn (34539/8192) (34677/8192) hT hL36 (by norm_num)
  have hd36 := dtrig _ (2163/512) (69/8192) (by norm_num) hx36
  have hc36 : (-4761061447/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4612084357/10000000000) := cos_encl2 _ (2163/512) (isub (-4761061447/10000000000) (-4612084357/10000000000) (imul_py (-2343328013/5000000000) (-2343244889/5000000000) pt280.1 hd36.1 (by norm_num)) (imul_nx (-74405421/10000000000) (74405421/10000000000) pt280.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8873231589/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8793968217/10000000000) := sin_encl2 _ (2163/512) (iadd (-8873231589/10000000000) (-8793968217/10000000000) (imul_py (-441687829/500000000) (-4416721613/5000000000) pt280.2 hd36.1 (by norm_num)) (imul_nx (-39475009/10000000000) (39475009/10000000000) pt280.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-99188863/1250000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-18949871/250000000) := imul_px (-99188863/1250000000) (-18949871/250000000) hp36 hc36 (by norm_num)
  have hi36 : (-739436583/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-180660793/1250000000) := imul_px (-739436583/5000000000) (-180660793/1250000000) hp36 hs36 (by norm_num)
  have hS36 : (-22494529711/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-10923991553/2500000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (448656851/500000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (643925623/625000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4454639/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4472593/1048576) := imul_nn (4454639/1048576) (4472593/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4359/1024) (8977/1048576) (by norm_num) hx37
  have hc37 : (-17905883/40000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4322548489/10000000000) := cos_encl2 _ (4359/1024) (isub (-17905883/40000000) (-4322548489/10000000000) (imul_py (-879918047/2000000000) (-1099857251/2500000000) pt281.1 hd37.1 (by norm_num)) (imul_nx (-15376103/2000000000) (15376103/2000000000) pt281.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-4508921989/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2235545979/2500000000) := sin_encl2 _ (4359/1024) (iadd (-4508921989/5000000000) (-2235545979/2500000000) (imul_py (-4490089247/5000000000) (-44899247/50000000) pt281.2 hd37.1 (by norm_num)) (imul_nx (-9416371/2500000000) (9416371/2500000000) pt281.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-367963987/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-87583619/1250000000) := imul_px (-367963987/5000000000) (-87583619/1250000000) hp37 hc37 (by norm_num)
  have hi37 : (-1482525859/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-724747293/5000000000) := imul_px (-1482525859/10000000000) (-724747293/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-11431246849/2500000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-11099158791/2500000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (7490611161/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (4426657691/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4487745/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4506047/1048576) := imul_nn (4487745/1048576) (4506047/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8783/2048) (9151/1048576) (by norm_num) hx38
  have hc38 : (-4191956559/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-4032700723/10000000000) := cos_encl2 _ (8783/2048) (isub (-4191956559/10000000000) (-4032700723/10000000000) (imul_py (-128512717/312500000) (-2056125169/5000000000) pt282.1 hd38.1 (by norm_num)) (imul_nx (-15909923/2000000000) (15909923/2000000000) pt282.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9151157193/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2269757879/2500000000) := sin_encl2 _ (8783/2048) (iadd (-9151157193/10000000000) (-2269757879/2500000000) (imul_py (-4557633957/5000000000) (-1822984159/2000000000) pt282.2 hd38.1 (by norm_num)) (imul_nx (-35889279/10000000000) (35889279/10000000000) pt282.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-136005139/2000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-161239971/2500000000) := imul_px (-136005139/2000000000) (-161239971/2500000000) hp38 hc38 (by norm_num)
  have hi38 : (-1484514913/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-726016077/5000000000) := imul_px (-1484514913/10000000000) (-726016077/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-46405013091/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-5630199381/1250000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (750762031/1250000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (1850320807/2500000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4519481/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4537799/1048576) := imul_nn (4519481/1048576) (4537799/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8845/2048) (9159/1048576) (by norm_num) hx39
  have hc39 : (-15294079/39062500) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-750759607/2000000000) := cos_encl2 _ (8845/2048) (isub (-15294079/39062500) (-750759607/2000000000) (imul_py (-3834614271/10000000000) (-958616997/2500000000) pt283.1 hd39.1 (by norm_num)) (imul_nx (-80669953/10000000000) (80669953/10000000000) pt283.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-1853812629/2000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9201722393/10000000000) := sin_encl2 _ (8845/2048) (iadd (-1853812629/2000000000) (-9201722393/10000000000) (imul_py (-9235568927/10000000000) (-9235216611/10000000000) pt283.2 hd39.1 (by norm_num)) (imul_nx (-16747109/5000000000) (16747109/5000000000) pt283.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-626947789/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-592547413/10000000000) := imul_px (-626947789/10000000000) (-592547413/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-742119641/5000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-726258679/5000000000) := imul_px (-742119641/5000000000) (-726258679/5000000000) hp39 hs39 (by norm_num)
  have hS39 : (-587899511/125000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-45634142461/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (2260928483/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (594876587/1000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4550585/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4569159/1048576) := imul_nn (4550585/1048576) (4569159/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4453/1024) (9287/1048576) (by norm_num) hx40
  have hc40 : (-182032187/500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1737479613/5000000000) := cos_encl2 _ (4453/1024) (isub (-182032187/500000000) (-1737479613/5000000000) (imul_py (-444733907/1250000000) (-355773171/1000000000) pt284.1 hd40.1 (by norm_num)) (imul_nx (-20693121/2500000000) (20693121/2500000000) pt284.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-1875436299/2000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-372551697/400000000) := sin_encl2 _ (4453/1024) (iadd (-1875436299/2000000000) (-372551697/400000000) (imul_py (-1869134047/2000000000) (-1869060737/2000000000) pt284.2 hd40.1 (by norm_num)) (imul_nx (-1575563/500000000) (1575563/500000000) pt284.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-575636803/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-270789189/5000000000) := imul_px (-575636803/10000000000) (-270789189/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-741331913/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-290314117/2000000000) := imul_px (-741331913/5000000000) (-290314117/2000000000) hp40 hs40 (by norm_num)
  have hS40 : (-47607597683/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-46175720839/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (151959657/500000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (899439057/2000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (71585/16384) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (71871/16384) := imul_nn (71585/16384) (71871/16384) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4483/1024) (143/16384) (by norm_num) hx41
  have hc41 : (-3365028619/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1600007899/5000000000) := cos_encl2 _ (4483/1024) (isub (-3365028619/10000000000) (-1600007899/5000000000) (imul_py (-131303389/400000000) (-820614923/2500000000) pt285.1 hd41.1 (by norm_num)) (imul_nx (-41221947/5000000000) (41221947/5000000000) pt285.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2368632471/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2354217279/2500000000) := sin_encl2 _ (4483/1024) (iadd (-2368632471/2500000000) (-2354217279/2500000000) (imul_py (-4722939697/5000000000) (-4722759803/5000000000) pt285.2 hd41.1 (by norm_num)) (imul_nx (-2865049/1000000000) (2865049/1000000000) pt285.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-525529593/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-6157009/125000000) := imul_px (-525529593/10000000000) (-6157009/125000000) hp41 hc41 (by norm_num)
  have hi41 : (-73983707/500000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-724743271/5000000000) := imul_px (-73983707/500000000) (-724743271/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-12033281819/2500000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-46668281559/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (1559519/10000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (3047708743/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (576373/131072) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (578699/131072) := imul_nn (576373/131072) (578699/131072) hT hL42 (by norm_num)
  have hd42 := dtrig _ (141/32) (1163/131072) (by norm_num) hx42
  have hc42 : (-619679647/2000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-292907099/1000000000) := cos_encl2 _ (141/32) (isub (-619679647/2000000000) (-292907099/1000000000) (imul_py (-753448483/2500000000) (-3013675293/10000000000) pt286.1 hd42.1 (by norm_num)) (imul_nx (-84604303/10000000000) (84604303/10000000000) pt286.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9561784411/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9507926361/10000000000) := sin_encl2 _ (141/32) (iadd (-9561784411/10000000000) (-9507926361/10000000000) (imul_py (-476752153/500000000) (-148979183/156250000) pt286.2 hd42.1 (by norm_num)) (imul_nx (-26741351/10000000000) (26741351/10000000000) pt286.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-95618733/2000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-445414181/10000000000) := imul_px (-95618733/2000000000) (-445414181/10000000000) hp42 hc42 (by norm_num)
  have hi42 : (-368854179/2500000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1445839057/10000000000) := imul_px (-368854179/2500000000) (-1445839057/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-48611220941/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-2355684787/500000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (21025571/2500000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (800934843/5000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (4640207/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4658737/1048576) := imul_nn (4640207/1048576) (4658737/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9081/2048) (9265/1048576) (by norm_num) hx43
  have hc43 : (-2832239461/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-166388503/625000000) := cos_encl2 _ (9081/2048) (isub (-2832239461/10000000000) (-166388503/625000000) (imul_py (-85852543/312500000) (-2747174133/10000000000) pt287.1 hd43.1 (by norm_num)) (imul_nx (-16991617/2000000000) (16991617/2000000000) pt287.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-4819746929/5000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4795284851/5000000000) := sin_encl2 _ (9081/2048) (iadd (-4819746929/5000000000) (-4795284851/5000000000) (imul_py (-9615219449/10000000000) (-9614844111/10000000000) pt287.2 hd43.1 (by norm_num)) (imul_nx (-24274409/10000000000) (24274409/10000000000) pt287.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-431912899/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-400062591/10000000000) := imul_px (-431912899/10000000000) (-400062591/10000000000) hp43 hc43 (by norm_num)
  have hi43 : (-294002099/2000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-57648637/400000000) := imul_px (-294002099/2000000000) (-57648637/400000000) hp43 hs43 (by norm_num)
  have hS43 : (-613039173/125000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-47513758331/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-1385908211/10000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (160653761/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1167153/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1171919/262144) := imul_nn (1167153/262144) (1171919/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (9137/2048) (2383/262144) (by norm_num) hx44
  have hc44 : (-2571427541/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-47904237/200000000) := cos_encl2 _ (9137/2048) (isub (-2571427541/10000000000) (-47904237/200000000) (imul_py (-2483371/10000000) (-2483268391/10000000000) pt288.1 hd44.1 (by norm_num)) (imul_nx (-88056541/10000000000) (88056541/10000000000) pt288.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-4854655813/5000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9663761599/10000000000) := sin_encl2 _ (9137/2048) (iadd (-4854655813/5000000000) (-9663761599/10000000000) (imul_py (-9686736731/10000000000) (-4843168247/5000000000) pt288.2 hd44.1 (by norm_num)) (imul_nx (-4514979/2000000000) (4514979/2000000000) pt288.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-15506307/400000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-355792953/10000000000) := imul_px (-15506307/400000000) (-355792953/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-731867631/5000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1435488173/10000000000) := imul_px (-731867631/5000000000) (-1435488173/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-9886158303/2000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-11967387821/2500000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-2849643473/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-318708603/2500000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (4696337/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4715247/1048576) := imul_nn (4696337/1048576) (4715247/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (9191/2048) (9455/1048576) (by norm_num) hx45
  have hc45 : (-2315030599/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-213912963/1000000000) := cos_encl2 _ (9191/2048) (isub (-2315030599/10000000000) (-213912963/1000000000) (imul_py (-445425077/2000000000) (-556758711/2500000000) pt289.1 hd45.1 (by norm_num)) (imul_nx (-43952607/5000000000) (43952607/5000000000) pt289.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-610557723/625000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-2432090827/2500000000) := sin_encl2 _ (9191/2048) (iadd (-610557723/625000000) (-2432090827/2500000000) (imul_py (-9748841599/10000000000) (-9748445277/10000000000) pt289.2 hd45.1 (by norm_num)) (imul_nx (-20081969/10000000000) (20081969/10000000000) pt289.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-5392261/156250000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-157087831/5000000000) := imul_px (-5392261/156250000) (-157087831/5000000000) hp45 hc45 (by norm_num)
  have hi45 : (-728133243/5000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1428812423/10000000000) := imul_px (-728133243/5000000000) (-1428812423/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-49775896219/10000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-24091863473/5000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-4305909959/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-540729367/2000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4723453/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4742403/1048576) := imul_nn (4723453/1048576) (4742403/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (2311/512) (9475/1048576) (by norm_num) hx46
  have hc46 : (-2062700859/10000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-942727729/5000000000) := cos_encl2 _ (2311/512) (isub (-2062700859/10000000000) (-942727729/5000000000) (imul_py (-246764807/1250000000) (-1974037861/10000000000) pt290.1 hd46.1 (by norm_num)) (imul_nx (-88582403/10000000000) (88582403/10000000000) pt290.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-9821044693/10000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9784967949/10000000000) := sin_encl2 _ (2311/512) (iadd (-9821044693/10000000000) (-9784967949/10000000000) (imul_py (-9803206431/10000000000) (-9802806211/10000000000) pt290.2 hd46.1 (by norm_num)) (imul_nx (-8919131/5000000000) (8919131/5000000000) pt290.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-38016119/1250000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-273868291/10000000000) := imul_px (-38016119/1250000000) (-273868291/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-724017739/5000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1421297141/10000000000) := imul_px (-724017739/5000000000) (-1421297141/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-50080025171/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-48457595237/10000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-5753945437/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-515617997/1250000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (4749985/1048576) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (4769119/1048576) := imul_nn (4749985/1048576) (4769119/1048576) hT hL47 (by norm_num)
  have hd47 := dtrig _ (581/128) (9567/1048576) (by norm_num) hx47
  have hc47 : (-907235157/5000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1634656611/10000000000) := cos_encl2 _ (581/128) (isub (-907235157/5000000000) (-1634656611/10000000000) (imul_py (-862299677/5000000000) (-1724527571/10000000000) pt291.1 hd47.1 (by norm_num)) (imul_nx (-1123387/125000000) (1123387/125000000) pt291.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-9865900237/10000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1966804089/2000000000) := sin_encl2 _ (581/128) (iadd (-9865900237/10000000000) (-1966804089/2000000000) (imul_py (-9850165333/10000000000) (-9849755349/10000000000) pt291.2 hd47.1 (by norm_num)) (imul_nx (-1966863/1250000000) (1966863/1250000000) pt291.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-264667971/10000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-234879699/10000000000) := imul_px (-264667971/10000000000) (-234879699/10000000000) hp47 hc47 (by norm_num)
  have hi47 : (-1439090943/10000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-1413025681/10000000000) := imul_px (-1439090943/10000000000) (-1413025681/10000000000) hp47 hs47 (by norm_num)
  have hS47 : (-25172346571/5000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-6086559367/1250000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-359651819/500000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-5537969657/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (4775959/1048576) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (4795369/1048576) := imul_nn (4775959/1048576) (4795369/1048576) hT hL48 (by norm_num)
  have hd48 := dtrig _ (9347/2048) (9705/1048576) (by norm_num) hx48
  have hc48 : (-98145893/625000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-693598981/5000000000) := cos_encl2 _ (9347/2048) (isub (-98145893/625000000) (-693598981/5000000000) (imul_py (-295759559/2000000000) (-295746891/2000000000) pt292.1 hd48.1 (by norm_num)) (imul_nx (-91536493/10000000000) (91536493/10000000000) pt292.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-9903740321/10000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-4937971479/5000000000) := sin_encl2 _ (9347/2048) (iadd (-9903740321/10000000000) (-4937971479/5000000000) (imul_py (-4945026721/5000000000) (-9889629837/10000000000) pt292.2 hd48.1 (by norm_num)) (imul_nx (-13686879/10000000000) (13686879/10000000000) pt292.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-226658461/10000000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-49304901/2500000000) := imul_px (-226658461/10000000000) (-49304901/2500000000) hp48 hc48 (by norm_num)
  have hi48 : (-357370809/2500000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-1404074701/10000000000) := imul_px (-357370809/2500000000) (-1404074701/10000000000) hp48 hs48 (by norm_num)
  have hS48 : (-50571351603/10000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-2444484727/500000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-134726869/156250000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-3471022179/5000000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (4800977/1048576) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (4820527/1048576) := imul_nn (4800977/1048576) (4820527/1048576) hT hL49 (by norm_num)
  have hd49 := dtrig _ (2349/512) (9775/1048576) (by norm_num) hx49
  have hc49 : (-1334270009/10000000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-1149215777/10000000000) := cos_encl2 _ (2349/512) (isub (-1334270009/10000000000) (-1149215777/10000000000) (imul_py (-77610617/625000000) (-620857957/5000000000) pt293.1 hd49.1 (by norm_num)) (imul_nx (-92500137/10000000000) (92500137/10000000000) pt293.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-4967088417/5000000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-991059371/1000000000) := sin_encl2 _ (2349/512) (iadd (-4967088417/5000000000) (-991059371/1000000000) (imul_py (-620162553/625000000) (-310067803/312500000) pt293.2 hd49.1 (by norm_num)) (imul_nx (-5787993/5000000000) (5787993/5000000000) pt293.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-190610229/10000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-161696557/10000000000) := imul_px (-190610229/10000000000) (-161696557/10000000000) hp49 hc49 (by norm_num)
  have hi49 : (-1419169811/10000000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-1394436903/10000000000) := imul_px (-1419169811/10000000000) (-1394436903/10000000000) hp49 hs49 (by norm_num)
  have hS49 : (-6345245229/1250000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-49051391097/10000000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-10041689427/10000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-8336481261/10000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (4826129/1048576) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (4845551/1048576) := imul_nn (4826129/1048576) (4845551/1048576) hT hL50 (by norm_num)
  have hd50 := dtrig _ (9445/2048) (9711/1048576) (by norm_num) hx50
  have hc50 : (-1096174473/10000000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-455922373/5000000000) := cos_encl2 _ (9445/2048) (isub (-1096174473/10000000000) (-455922373/5000000000) (imul_py (-1004031139/10000000000) (-12549851/125000000) pt294.1 hd50.1 (by norm_num)) (imul_nx (-46071667/5000000000) (46071667/5000000000) pt294.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-9958766867/10000000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-496987163/500000000) := sin_encl2 _ (9445/2048) (iadd (-9958766867/10000000000) (-496987163/500000000) (imul_py (-4974734201/5000000000) (-397961669/400000000) pt294.2 hd50.1 (by norm_num)) (imul_nx (-1859693/2000000000) (1859693/2000000000) pt294.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-31004527/2000000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-31749637/2500000000) := imul_px (-31004527/2000000000) (-31749637/2500000000) hp50 hc50 (by norm_num)
  have hi50 : (-704191859/5000000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-1384372697/10000000000) := imul_px (-704191859/5000000000) (-1384372697/10000000000) hp50 hs50 (by norm_num)
  have hS50 : (-50916984467/10000000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-9835677929/2000000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-2290014629/2000000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-4860426979/5000000000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (4850753/1048576) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (4870079/1048576) := imul_nn (4850753/1048576) (4870079/1048576) hT hL51 (by norm_num)
  have hd51 := dtrig _ (9493/2048) (9663/1048576) (by norm_num) hx51
  have hc51 : (-862465607/10000000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-678673811/10000000000) := cos_encl2 _ (9493/2048) (isub (-862465607/10000000000) (-678673811/10000000000) (imul_py (-77058607/1000000000) (-192638337/2500000000) pt295.1 hd51.1 (by norm_num)) (imul_nx (-91879537/10000000000) (91879537/10000000000) pt295.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-4988683437/5000000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-9962741071/10000000000) := sin_encl2 _ (9493/2048) (iadd (-4988683437/5000000000) (-9962741071/10000000000) (imul_py (-9970265649/10000000000) (-1246230287/1250000000) pt295.2 hd51.1 (by norm_num)) (imul_nx (-284049/400000000) (284049/400000000) pt295.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-120769489/10000000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-46792393/5000000000) := imul_px (-120769489/10000000000) (-46792393/5000000000) hp51 hc51 (by norm_num)
  have hi51 : (-21829883/156250000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-1373798403/10000000000) := imul_px (-21829883/156250000) (-1373798403/10000000000) hp51 hs51 (by norm_num)
  have hS51 : (-12759438489/2500000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-49271974431/10000000000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-12847185657/10000000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-11094652361/10000000000) := SI_step 50 hI50 hi51 (by norm_num)
  have hL52 := logb52
  have hp52 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-σ) ∧ (((52:ℕ)):ℝ)^(-σ) ≤ (290823/2097152) := rpow_mid 52 (by norm_num) rp151 rp152 h1 h2
  have hx52 : (4874709/1048576) ≤ t * Real.log (((52:ℕ)):ℝ) ∧ t * Real.log (((52:ℕ)):ℝ) ≤ (4894251/1048576) := imul_nn (4874709/1048576) (4894251/1048576) hT hL52 (by norm_num)
  have hd52 := dtrig _ (2385/512) (9771/1048576) (by norm_num) hx52
  have hc52 : (-634640187/10000000000) ≤ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ≤ (-224261583/5000000000) := cos_encl2 _ (2385/512) (isub (-634640187/10000000000) (-224261583/5000000000) (imul_py (-270796717/5000000000) (-541569919/10000000000) pt296.1 hd52.1 (by norm_num)) (imul_nx (-93046753/10000000000) (93046753/10000000000) pt296.2 hd52.2 (by norm_num)) (by norm_num))
  have hs52 : (-1248796227/1250000000) ≤ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ≤ (-399193711/400000000) := sin_encl2 _ (2385/512) (iadd (-1248796227/1250000000) (-399193711/400000000) (imul_py (-9985323057/10000000000) (-4992444767/5000000000) pt296.2 hd52.1 (by norm_num)) (imul_nx (-5046759/10000000000) (5046759/10000000000) pt296.1 hd52.2 (by norm_num)) (by norm_num))
  have hr52 : (-2750277/312500000) ≤ rr 52 σ t ∧ rr 52 σ t ≤ (-6124627/1000000000) := imul_px (-2750277/312500000) (-6124627/1000000000) hp52 hc52 (by norm_num)
  have hi52 : (-1385416661/10000000000) ≤ ii 52 σ t ∧ ii 52 σ t ≤ (-68137857/500000000) := imul_px (-1385416661/10000000000) (-68137857/500000000) hp52 hs52 (by norm_num)
  have hS52 : (-2556288141/500000000) ≤ SR 52 σ t ∧ SR 52 σ t ≤ (-49333220701/10000000000) := SR_step 51 hS51 hr52 (by norm_num)
  have hI52 : (-7116301159/5000000000) ≤ SI 52 σ t ∧ SI 52 σ t ≤ (-12457409501/10000000000) := SI_step 51 hI51 hi52 (by norm_num)
  have hL53 := logb53
  have hp53 : (567265/4194304) ≤ (((53:ℕ)):ℝ)^(-σ) ∧ (((53:ℕ)):ℝ)^(-σ) ≤ (1152265/8388608) := rpow_mid 53 (by norm_num) rp154 rp155 h1 h2
  have hx53 : (4898209/1048576) ≤ t * Real.log (((53:ℕ)):ℝ) ∧ t * Real.log (((53:ℕ)):ℝ) ≤ (4917855/1048576) := imul_nn (4898209/1048576) (4917855/1048576) hT hL53 (by norm_num)
  have hd53 := dtrig _ (4793/1024) (9823/1048576) (by norm_num) hx53
  have hc53 : (-82165651/2000000000) ≤ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ≤ (-44709951/2000000000) := cos_encl2 _ (4793/1024) (isub (-82165651/2000000000) (-44709951/2000000000) (imul_py (-63439193/2000000000) (-63436409/2000000000) pt297.1 hd53.1 (by norm_num)) (imul_nx (-9363229/1000000000) (9363229/1000000000) pt297.2 hd53.2 (by norm_num)) (by norm_num))
  have hs53 : (-1249742443/1250000000) ≤ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ≤ (-1248944753/1250000000) := sin_encl2 _ (4793/1024) (iadd (-1249742443/1250000000) (-1248944753/1250000000) (imul_py (-999496807/1000000000) (-4997264749/5000000000) pt297.2 hd53.1 (by norm_num)) (imul_nx (-1485737/5000000000) (1485737/5000000000) pt297.1 hd53.2 (by norm_num)) (by norm_num))
  have hr53 : (-28215827/5000000000) ≤ rr 53 σ t ∧ rr 53 σ t ≤ (-1209373/400000000) := imul_px (-28215827/5000000000) (-1209373/400000000) hp53 hc53 (by norm_num)
  have hi53 : (-274664779/2000000000) ≤ ii 53 σ t ∧ ii 53 σ t ≤ (-337830851/2500000000) := imul_px (-274664779/2000000000) (-337830851/2500000000) hp53 hs53 (by norm_num)
  have hS53 : (-25591097237/5000000000) ≤ SR 53 σ t ∧ SR 53 σ t ≤ (-24681727513/5000000000) := SR_step 52 hS52 hr53 (by norm_num)
  have hI53 : (-15605926213/10000000000) ≤ SI 53 σ t ∧ SI 53 σ t ≤ (-2761746581/2000000000) := SI_step 52 hI52 hi53 (by norm_num)
  have e1 := imul_nx (6122225379/2500000000) (25591097237/10000000000) hM hS53 (by norm_num)
  have e2 := imul_px (-921725017/500000000) (-4061709327/2500000000) hT hI53 (by norm_num)
  have e3 := icmul (-1495438831/5000000000) (-64096769/400000000) (((53:ℕ)):ℝ) (by positivity) hr53 (by norm_num)
  have hPR : (1531761757/5000000000) ≤ PRe 53 σ t ∧ PRe 53 σ t ≤ (120966261/156250000) := iadd (1531761757/5000000000) (120966261/156250000) (iadd (756800147/1250000000) (9344259929/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-60458967223/10000000000) (-29039595027/5000000000) hT hS53 (by norm_num)
  have f2 := imul_nx (6850426089/10000000000) (7802963107/10000000000) hM hI53 (by norm_num)
  have f3 := icmul (-14557233287/2000000000) (-17905035103/2500000000) (((53:ℕ)):ℝ) (by positivity) hi53 (by norm_num)
  have hPI : (1679105041/5000000000) ≤ PIm 53 σ t ∧ PIm 53 σ t ≤ (1964137573/2500000000) := isub (1679105041/5000000000) (1964137573/2500000000) (isub (-6826193033/1000000000) (-64929616143/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1531761757/5000000000)^2 ≤ PRe 53 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1679105041/5000000000)^2 ≤ PIm 53 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 53 σ t (1/2) (129/256) (189/160) (1152265/8388608) (1531761757/5000000000) (1679105041/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp53.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨47, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt246.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt246.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt246.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt246.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4801911837/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4833992989/10000000000) := imul_nn (4801911837/10000000000) (4833992989/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2560282593/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5152329649/10000000000) := imul_nn (2560282593/5000000000) (5152329649/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14801911837/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14833992989/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2560282593/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5152329649/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt247.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt247.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt247.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt247.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1543688463/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1581468237/10000000000) := imul_nn (1543688463/10000000000) (1581468237/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5503304713/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5535810799/10000000000) := imul_nn (5503304713/10000000000) (5535810799/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (163456003/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8207730613/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10623869899/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (334004389/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt248.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt248.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt248.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt248.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-331774969/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-297565451/10000000000) := imul_px (-331774969/10000000000) (-297565451/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4935119241/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1241004387/2500000000) := imul_nn (4935119241/10000000000) (1241004387/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (16013825331/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (644715831/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (777949457/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3913039499/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt249.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt249.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt249.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt249.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-144228483/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-350242961/2500000000) := imul_px (-144228483/1000000000) (-350242961/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4177218017/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2107297843/5000000000) := imul_nn (4177218017/10000000000) (2107297843/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14571540501/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14716923931/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19736207157/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9933376841/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt250.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt250.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt250.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt250.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1052092849/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-412086567/2000000000) := imul_px (-1052092849/5000000000) (-412086567/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (688202083/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3482812167/10000000000) := imul_nn (688202083/2000000000) (3482812167/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12467354803/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1582061387/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5794304393/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23349565849/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt251.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt251.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt251.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt251.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2495345941/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-61260033/250000000) := imul_px (-2495345941/10000000000) (-61260033/250000000) hp7 hc7 (by norm_num)
  have hi7 : (555885687/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (70595269/250000000) := imul_nn (555885687/2000000000) (70595269/250000000) hp7 hs7 (by norm_num)
  have hS7 : (4986004431/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (637880611/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25956646007/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26173376609/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt252.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt252.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt252.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt252.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1358085539/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-534343909/2000000000) := imul_px (-1358085539/5000000000) (-534343909/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (1100212963/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2245818711/10000000000) := imul_nn (1100212963/5000000000) (2245818711/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (906979723/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7534370231/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28157071933/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (710479883/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt253.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt253.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt253.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt253.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1412107983/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2782328249/10000000000) := imul_px (-1412107983/5000000000) (-2782328249/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (425432743/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1745479753/10000000000) := imul_nn (425432743/2500000000) (1745479753/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2215810909/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2376020991/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5971760581/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30164675073/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt254.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt254.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt254.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt254.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2859501867/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-88109541/312500000) := imul_px (-2859501867/10000000000) (-88109541/312500000) hp10 hc10 (by norm_num)
  have hi10 : (317794883/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1314479199/10000000000) := imul_nn (317794883/2500000000) (1314479199/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1572119951/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (193253667/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31129982437/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (983723571/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt255.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt255.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt255.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt255.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-569102419/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1404100383/5000000000) := imul_px (-569102419/2000000000) (-1404100383/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (900118991/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (94185661/1000000000) := imul_nn (900118991/10000000000) (94185661/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (-79587009/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-27364503/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8007525357/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16210505441/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt256.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt256.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt256.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt256.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-559710401/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-552854463/2000000000) := imul_px (-559710401/2000000000) (-552854463/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (578748157/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (618165361/10000000000) := imul_nn (578748157/10000000000) (618165361/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-4071944149/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3639936411/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6521769917/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33039176243/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt257.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt257.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt257.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt257.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2728832719/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-107907201/400000000) := imul_px (-2728832719/10000000000) (-107907201/400000000) hp13 hc13 (by norm_num)
  have hi13 : (60531197/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (84747921/2500000000) := imul_nn (60531197/2000000000) (84747921/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1700194217/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1584404109/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3291150557/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33378167927/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt258.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt258.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt258.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt258.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2644497999/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-523264181/2000000000) := imul_px (-2644497999/10000000000) (-523264181/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (62702369/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (12091687/1250000000) := imul_nn (62702369/10000000000) (12091687/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-9445274867/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8953937341/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32974207939/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33474901423/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt259.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt259.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt259.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt259.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2492549/9765625) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2523787179/10000000000) := imul_px (-2492549/9765625) (-2523787179/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-9143401/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-13990061/1250000000) := imul_px (-9143401/625000000) (-13990061/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (-11997645043/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-286943113/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32827913523/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6672596187/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt260.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt260.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt260.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt260.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-613805631/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-484930261/2000000000) := imul_px (-613805631/2500000000) (-484930261/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-329250973/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-293829007/10000000000) := imul_px (-329250973/10000000000) (-293829007/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-14452867567/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-556095033/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (649973251/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (4133643991/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt261.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt261.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt261.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt261.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2354707171/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1161144201/5000000000) := imul_px (-2354707171/10000000000) (-1161144201/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-489754527/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-452353629/10000000000) := imul_px (-489754527/10000000000) (-452353629/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-8403787369/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-16224664227/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32008908023/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (32616798299/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt262.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt262.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt262.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt262.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-225281941/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-6934281/31250000) := imul_px (-225281941/1000000000) (-6934281/31250000) hp18 hc18 (by norm_num)
  have hi18 : (-157171717/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-118086411/2000000000) := imul_px (-157171717/2500000000) (-118086411/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4765098537/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18443634147/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (6276044231/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (8006591561/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt263.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt263.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt263.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt263.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2150931313/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1058112941/5000000000) := imul_px (-2150931313/10000000000) (-1058112941/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-374454563/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-710935649/10000000000) := imul_px (-374454563/5000000000) (-710935649/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-21211325461/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-20559860029/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (30631312029/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6263086119/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp192 rp193 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt264.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt264.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt264.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt264.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2049922697/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2014269779/10000000000) := imul_px (-2049922697/10000000000) (-2014269779/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-854991131/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-408223411/5000000000) := imul_px (-854991131/10000000000) (-408223411/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-11630624079/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1410883113/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14888160449/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (30498983773/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (3756073/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3771351/1048576) := imul_nn (3756073/1048576) (3771351/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7351/2048) (7639/1048576) (by norm_num) hx21
  have hc21 : (-9045720383/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8982399341/10000000000) := cos_encl2 _ (7351/2048) (isub (-9045720383/10000000000) (-8982399341/10000000000) (imul_py (-1802835893/2000000000) (-9013940259/10000000000) pt265.1 hd21.1 (by norm_num)) (imul_nx (-15770459/5000000000) (15770459/5000000000) pt265.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-439516917/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4263715553/10000000000) := sin_encl2 _ (7351/2048) (iadd (-439516917/1000000000) (-4263715553/10000000000) (imul_py (-4329499807/10000000000) (-1082346229/2500000000) pt265.2 hd21.1 (by norm_num)) (imul_nx (-65669363/10000000000) (65669363/10000000000) pt265.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-390120609/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-239255831/1250000000) := imul_px (-390120609/2000000000) (-239255831/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-473883229/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-454274529/5000000000) := imul_px (-473883229/5000000000) (-454274529/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-25211851203/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-3061022057/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (720713861/250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5918086943/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp196 rp197 h1 h2
  have hx22 : (953363/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (957165/262144) := imul_nn (953363/262144) (957165/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7463/2048) (1901/262144) (by norm_num) hx22
  have hc22 : (-4399487187/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4364449441/5000000000) := cos_encl2 _ (7463/2048) (isub (-4399487187/5000000000) (-4364449441/5000000000) (imul_py (-8764051849/10000000000) (-8763821407/10000000000) pt266.1 hd22.1 (by norm_num)) (imul_nx (-1396901/400000000) (1396901/400000000) pt266.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1219824783/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-148501977/312500000) := sin_encl2 _ (7463/2048) (iadd (-1219824783/2500000000) (-148501977/312500000) (imul_py (-4815744511/10000000000) (-963123577/2000000000) pt266.2 hd22.1 (by norm_num)) (imul_nx (-63554621/10000000000) (63554621/10000000000) pt266.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-370686887/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-227075463/1250000000) := imul_px (-370686887/2000000000) (-227075463/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-1027785813/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-98896961/1000000000) := imul_px (-1027785813/10000000000) (-98896961/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-13532642819/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-41101219/15625000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (27800768627/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5720293021/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp198 rp199 h1 h2
  have hx23 : (3867961/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3883719/1048576) := imul_nn (3867961/1048576) (3883719/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3785/1024) (7879/1048576) (by norm_num) hx23
  have hc23 : (-4270089447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-423039433/500000000) := cos_encl2 _ (3785/1024) (isub (-4270089447/5000000000) (-423039433/500000000) (imul_py (-2125150941/2500000000) (-850036379/1000000000) pt267.1 hd23.1 (by norm_num)) (imul_nx (-3957513/1000000000) (3957513/1000000000) pt267.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-213229043/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1300707579/2500000000) := sin_encl2 _ (3785/1024) (iadd (-213229043/400000000) (-1300707579/2500000000) (imul_py (-2633426269/5000000000) (-5266703853/10000000000) pt267.2 hd23.1 (by norm_num)) (imul_nx (-63873537/10000000000) (63873537/10000000000) pt267.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-351814801/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-344300899/2000000000) := imul_px (-351814801/2000000000) (-344300899/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-219600591/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-529306199/5000000000) := imul_px (-219600591/2000000000) (-529306199/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-28824359643/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-5605256931/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (3337845709/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (27542852707/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp200 rp201 h1 h2
  have hx24 : (3920717/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3936435/1048576) := imul_nn (3920717/1048576) (3936435/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7673/2048) (7859/1048576) (by norm_num) hx24
  have hc24 : (-8267709037/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1022777841/1250000000) := cos_encl2 _ (7673/2048) (isub (-8267709037/10000000000) (-1022777841/1250000000) (imul_py (-514067587/625000000) (-8224850373/10000000000) pt268.1 hd24.1 (by norm_num)) (imul_nx (-8525529/2000000000) (8525529/2000000000) pt268.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-229967191/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2812863633/5000000000) := sin_encl2 _ (7673/2048) (iadd (-229967191/400000000) (-2812863633/5000000000) (imul_py (-2843766697/5000000000) (-5687373647/10000000000) pt268.2 hd24.1 (by norm_num)) (imul_nx (-61646381/10000000000) (61646381/10000000000) pt268.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-833409527/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-407307603/2500000000) := imul_px (-833409527/5000000000) (-407307603/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (-231813731/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-56009267/500000000) := imul_px (-231813731/2000000000) (-56009267/500000000) hp24 hs24 (by norm_num)
  have hS24 : (-30491178697/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-29655515067/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (25543697017/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (26422667367/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp202 rp203 h1 h2
  have hx25 : (496397/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (498419/131072) := imul_nn (496397/131072) (498419/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1943/512) (1011/131072) (by norm_num) hx25
  have hc25 : (-499220627/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7893525571/10000000000) := cos_encl2 _ (1943/512) (isub (-499220627/625000000) (-7893525571/10000000000) (imul_py (-794064591/1000000000) (-7940409693/10000000000) pt269.1 hd25.1 (by norm_num)) (imul_nx (-23442061/5000000000) (23442061/5000000000) pt269.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-613958259/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3008452159/5000000000) := sin_encl2 _ (1943/512) (iadd (-613958259/1000000000) (-3008452159/5000000000) (imul_py (-6078333863/10000000000) (-1215630609/2000000000) pt269.2 hd25.1 (by norm_num)) (imul_nx (-61248727/10000000000) (61248727/10000000000) pt269.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1577546151/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-192437319/1250000000) := imul_px (-1577546151/10000000000) (-192437319/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (-151571807/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1173495341/10000000000) := imul_px (-151571807/1250000000) (-1173495341/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-2004295303/625000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-31195013619/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (24331122561/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (12624586013/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp204 rp205 h1 h2
  have hx26 : (2009603/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2017789/524288) := imul_nn (2009603/524288) (2017789/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3933/1024) (4093/524288) (by norm_num) hx26
  have hc26 : (-120369401/156250000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7602915413/10000000000) := cos_encl2 _ (3933/1024) (isub (-120369401/156250000) (-7602915413/10000000000) (imul_py (-153067903/200000000) (-7653161927/10000000000) pt270.1 hd26.1 (by norm_num)) (imul_nx (-25123257/5000000000) (25123257/5000000000) pt270.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6496016119/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-797040409/1250000000) := sin_encl2 _ (3933/1024) (iadd (-6496016119/10000000000) (-797040409/1250000000) (imul_py (-3218133881/5000000000) (-6436071629/10000000000) pt270.2 hd26.1 (by norm_num)) (imul_nx (-59748357/10000000000) (59748357/10000000000) pt270.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1491703277/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-58143169/400000000) := imul_px (-1491703277/10000000000) (-58143169/400000000) hp26 hc26 (by norm_num)
  have hi26 : (-1257863353/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1219070651/10000000000) := imul_px (-1257863353/10000000000) (-1219070651/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-10739337/3200000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-8162148211/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (2884157401/1250000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (192240811/80000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp206 rp207 h1 h2
  have hx27 : (1016411/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1020581/262144) := imul_nn (1016411/262144) (1020581/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7957/2048) (2085/262144) (by norm_num) hx27
  have hc27 : (-7413793907/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7305870823/10000000000) := cos_encl2 _ (7957/2048) (isub (-7413793907/10000000000) (-7305870823/10000000000) (imul_py (-1839987191/2500000000) (-3679857983/5000000000) pt271.1 hd27.1 (by norm_num)) (imul_nx (-53845143/10000000000) (53845143/10000000000) pt271.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3414204737/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3355559259/5000000000) := sin_encl2 _ (7957/2048) (iadd (-3414204737/5000000000) (-3355559259/5000000000) (imul_py (-6769871063/10000000000) (-6769656929/10000000000) pt271.2 hd27.1 (by norm_num)) (imul_nx (-58538411/10000000000) (58538411/10000000000) pt271.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1408535097/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-685136807/5000000000) := imul_px (-1408535097/10000000000) (-685136807/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-51892753/400000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-251744627/2000000000) := imul_px (-51892753/400000000) (-251744627/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17484481611/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-17009433229/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (21775940383/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (71160557/31250000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp208 rp209 h1 h2
  have hx28 : (2055355/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2063685/524288) := imul_nn (2055355/524288) (2063685/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8045/2048) (4165/524288) (by norm_num) hx28
  have hc28 : (-1423718901/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7005886707/10000000000) := cos_encl2 _ (8045/2048) (isub (-1423718901/2000000000) (-7005886707/10000000000) (imul_py (-7062352031/10000000000) (-7062129181/10000000000) pt272.1 hd28.1 (by norm_num)) (imul_nx (-28121237/5000000000) (28121237/5000000000) pt272.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1427175389/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7023445383/10000000000) := sin_encl2 _ (8045/2048) (iadd (-1427175389/2000000000) (-7023445383/10000000000) (imul_py (-110621451/156250000) (-884943683/1250000000) pt272.2 hd28.1 (by norm_num)) (imul_nx (-56104081/10000000000) (56104081/10000000000) pt272.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-663945821/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1289964779/10000000000) := imul_px (-663945821/5000000000) (-1289964779/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1331115481/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-258639557/2000000000) := imul_px (-1331115481/10000000000) (-258639557/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (-2268553429/625000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-35308831237/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (10222412451/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4295636091/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp210 rp211 h1 h2
  have hx29 : (1038571/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1042709/262144) := imul_nn (1038571/262144) (1042709/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4065/1024) (2069/262144) (by norm_num) hx29
  have hc29 : (-136413177/200000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6704163147/10000000000) := cos_encl2 _ (4065/1024) (isub (-136413177/200000000) (-6704163147/10000000000) (imul_py (-3381258157/5000000000) (-6762305683/10000000000) pt273.1 hd29.1 (by norm_num)) (imul_nx (-7267817/1250000000) (7267817/1250000000) pt273.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7420080969/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7313103729/10000000000) := sin_encl2 _ (4065/1024) (iadd (-7420080969/10000000000) (-7313103729/10000000000) (imul_py (-3683353537/5000000000) (-920809703/1250000000) pt273.2 hd29.1 (by norm_num)) (imul_nx (-10674779/2000000000) (10674779/2000000000) pt273.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-312503771/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1212607539/10000000000) := imul_px (-312503771/2500000000) (-1212607539/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-271974111/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1322748943/10000000000) := imul_px (-271974111/2000000000) (-1322748943/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-9386717487/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-4565179847/1250000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (19084954347/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2519428939/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp212 rp213 h1 h2
  have hx30 : (1049027/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1053245/262144) := imul_nn (1049027/262144) (1053245/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (2053/512) (2109/262144) (by norm_num) hx30
  have hc30 : (-1630904023/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3200306597/5000000000) := cos_encl2 _ (2053/512) (isub (-1630904023/2500000000) (-3200306597/5000000000) (imul_py (-6462219211/10000000000) (-258480403/400000000) pt274.1 hd30.1 (by norm_num)) (imul_nx (-61396881/10000000000) (61396881/10000000000) pt274.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7683485279/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1515851731/2000000000) := sin_encl2 _ (2053/512) (iadd (-7683485279/10000000000) (-1515851731/2000000000) (imul_py (-1526299091/2000000000) (-7631248479/10000000000) pt274.2 hd30.1 (by norm_num)) (imul_nx (-812341/156250000) (812341/156250000) pt274.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1175325303/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-227588637/2000000000) := imul_px (-1175325303/10000000000) (-227588637/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1384292781/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-67374527/500000000) := imul_px (-1384292781/10000000000) (-67374527/500000000) hp30 hs30 (by norm_num)
  have hS30 : (-38722195251/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37659381961/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (8850330783/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4701985243/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp214 rp215 h1 h2
  have hx31 : (4236543/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4253441/1048576) := imul_nn (4236543/1048576) (4253441/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8291/2048) (8449/1048576) (by norm_num) hx31
  have hc31 : (-6226559847/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3049726077/5000000000) := cos_encl2 _ (8291/2048) (isub (-6226559847/10000000000) (-3049726077/5000000000) (imul_py (-1540776509/2500000000) (-1232581193/2000000000) pt275.1 hd31.1 (by norm_num)) (imul_nx (-63453811/10000000000) (63453811/10000000000) pt275.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1981172873/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-782511623/1000000000) := sin_encl2 _ (8291/2048) (iadd (-1981172873/2500000000) (-782511623/1000000000) (imul_py (-7875031683/10000000000) (-7874776039/10000000000) pt275.2 hd31.1 (by norm_num)) (imul_nx (-49659809/10000000000) (49659809/10000000000) pt275.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1103422979/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-33327933/312500000) := imul_px (-1103422979/10000000000) (-33327933/312500000) hp31 hc31 (by norm_num)
  have hi31 : (-140435279/1000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-684113767/5000000000) := imul_px (-140435279/1000000000) (-684113767/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-3982561823/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38725875817/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2037038597/1250000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (8719856719/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp216 rp217 h1 h2
  have hx32 : (4275731/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4293101/1048576) := imul_nn (4275731/1048576) (4293101/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (523/128) (8685/1048576) (by norm_num) hx32
  have hc32 : (-5929836451/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2897718757/5000000000) := cos_encl2 _ (523/128) (isub (-5929836451/10000000000) (-2897718757/5000000000) (imul_py (-5862737533/10000000000) (-366408527/625000000) pt276.1 hd32.1 (by norm_num)) (imul_nx (-33549459/5000000000) (33549459/5000000000) pt276.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1629937831/2000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8052293133/10000000000) := sin_encl2 _ (523/128) (iadd (-1629937831/2000000000) (-8052293133/10000000000) (imul_py (-2025282521/2500000000) (-2025213051/2500000000) pt276.2 hd32.1 (by norm_num)) (imul_nx (-48559071/10000000000) (48559071/10000000000) pt276.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-517080949/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-249282559/2500000000) := imul_px (-517080949/5000000000) (-249282559/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-710651809/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1352961/9765625) := imul_px (-710651809/5000000000) (-1352961/9765625) hp32 hs32 (by norm_num)
  have hS32 : (-1276868129/312500000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-39723006053/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (7437502579/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (8027140687/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp218 rp219 h1 h2
  have hx33 : (2156847/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2165457/524288) := imul_nn (2156847/524288) (2165457/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4221/1024) (4305/524288) (by norm_num) hx33
  have hc33 : (-1126894599/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5497855133/10000000000) := cos_encl2 _ (4221/1024) (isub (-1126894599/2000000000) (-5497855133/10000000000) (imul_py (-173945559/312500000) (-34787939/62500000) pt277.1 hd33.1 (by norm_num)) (imul_nx (-68215107/10000000000) (68215107/10000000000) pt277.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4176669363/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8261648063/10000000000) := sin_encl2 _ (4221/1024) (iadd (-4176669363/5000000000) (-8261648063/10000000000) (imul_py (-4153816713/5000000000) (-8307353363/10000000000) pt277.2 hd33.1 (by norm_num)) (imul_nx (-457053/100000000) (457053/100000000) pt277.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-483765687/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-186252691/2000000000) := imul_px (-483765687/5000000000) (-186252691/2000000000) hp33 hc33 (by norm_num)
  have hi33 : (-358601297/2500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1399413177/10000000000) := imul_px (-358601297/2500000000) (-1399413177/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-20913655751/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-10163567377/2500000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (1344059997/1000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (14654868197/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp220 rp221 h1 h2
  have hx34 : (2175239/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2183929/524288) := imul_nn (2175239/524288) (2183929/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4257/1024) (4345/524288) (by norm_num) hx34
  have hc34 : (-1335310283/2500000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5200204509/10000000000) := cos_encl2 _ (4257/1024) (isub (-1335310283/2500000000) (-5200204509/10000000000) (imul_py (-5270813323/10000000000) (-2635316159/5000000000) pt278.1 hd34.1 (by norm_num)) (imul_nx (-70427809/10000000000) (70427809/10000000000) pt278.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8541829937/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8454175111/10000000000) := sin_encl2 _ (4257/1024) (iadd (-8541829937/10000000000) (-8454175111/10000000000) (imul_py (-8498148441/10000000000) (-8497856607/10000000000) pt278.2 hd34.1 (by norm_num)) (imul_nx (-5460187/1250000000) (5460187/1250000000) pt278.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-4517423/50000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-867592599/10000000000) := imul_px (-4517423/50000000) (-867592599/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1444872383/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-176309887/1250000000) := imul_px (-1444872383/10000000000) (-176309887/1250000000) hp34 hs34 (by norm_num)
  have hS34 : (-21365398051/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41521862107/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (11995727587/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (13244389101/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp222 rp223 h1 h2
  have hx35 : (4386253/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4403763/1048576) := imul_nn (4386253/1048576) (4403763/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (1073/256) (8755/1048576) (by norm_num) hx35
  have hc35 : (-5049744353/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1226184189/2500000000) := cos_encl2 _ (1073/256) (isub (-5049744353/10000000000) (-1226184189/2500000000) (imul_py (-4977327301/10000000000) (-311072113/625000000) pt279.1 hd35.1 (by norm_num)) (imul_nx (-18104263/2500000000) (18104263/2500000000) pt279.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1742972481/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8631444503/10000000000) := sin_encl2 _ (1073/256) (iadd (-1742972481/2000000000) (-8631444503/10000000000) (imul_py (-1734660923/2000000000) (-8673002293/10000000000) pt279.2 hd35.1 (by norm_num)) (imul_nx (-4155779/1000000000) (4155779/1000000000) pt279.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-841790907/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-806340093/10000000000) := imul_px (-841790907/10000000000) (-806340093/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-726382507/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-88688243/625000000) := imul_px (-726382507/5000000000) (-88688243/625000000) hp35 hs35 (by norm_num)
  have hS35 : (-43572587009/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-211641011/50000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (10542962573/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (11825377213/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp224 rp225 h1 h2
  have hx36 : (34539/8192) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (34677/8192) := imul_nn (34539/8192) (34677/8192) hT hL36 (by norm_num)
  have hd36 := dtrig _ (2163/512) (69/8192) (by norm_num) hx36
  have hc36 : (-4761061447/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4612084357/10000000000) := cos_encl2 _ (2163/512) (isub (-4761061447/10000000000) (-4612084357/10000000000) (imul_py (-2343328013/5000000000) (-2343244889/5000000000) pt280.1 hd36.1 (by norm_num)) (imul_nx (-74405421/10000000000) (74405421/10000000000) pt280.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8873231589/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8793968217/10000000000) := sin_encl2 _ (2163/512) (iadd (-8873231589/10000000000) (-8793968217/10000000000) (imul_py (-441687829/500000000) (-4416721613/5000000000) pt280.2 hd36.1 (by norm_num)) (imul_nx (-39475009/10000000000) (39475009/10000000000) pt280.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-391240303/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-74745841/1000000000) := imul_px (-391240303/5000000000) (-74745841/1000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1458315903/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1425196287/10000000000) := imul_px (-1458315903/10000000000) (-1425196287/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-8871013523/2000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-4307566061/1000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (908464667/1000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (5200090463/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp226 rp227 h1 h2
  have hx37 : (4454639/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4472593/1048576) := imul_nn (4454639/1048576) (4472593/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4359/1024) (8977/1048576) (by norm_num) hx37
  have hc37 : (-17905883/40000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4322548489/10000000000) := cos_encl2 _ (4359/1024) (isub (-17905883/40000000) (-4322548489/10000000000) (imul_py (-879918047/2000000000) (-1099857251/2500000000) pt281.1 hd37.1 (by norm_num)) (imul_nx (-15376103/2000000000) (15376103/2000000000) pt281.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-4508921989/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2235545979/2500000000) := sin_encl2 _ (4359/1024) (iadd (-4508921989/5000000000) (-2235545979/2500000000) (imul_py (-4490089247/5000000000) (-44899247/50000000) pt281.2 hd37.1 (by norm_num)) (imul_nx (-9416371/2500000000) (9416371/2500000000) pt281.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-72562051/1000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-690855293/10000000000) := imul_px (-72562051/1000000000) (-690855293/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-91360093/625000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-71459639/500000000) := imul_px (-91360093/625000000) (-71459639/500000000) hp37 hs37 (by norm_num)
  have hS37 : (-72129101/16000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-43766515903/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (3811442591/5000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (4485494073/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp228 rp229 h1 h2
  have hx38 : (4487745/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4506047/1048576) := imul_nn (4487745/1048576) (4506047/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8783/2048) (9151/1048576) (by norm_num) hx38
  have hc38 : (-4191956559/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-4032700723/10000000000) := cos_encl2 _ (8783/2048) (isub (-4191956559/10000000000) (-4032700723/10000000000) (imul_py (-128512717/312500000) (-2056125169/5000000000) pt282.1 hd38.1 (by norm_num)) (imul_nx (-15909923/2000000000) (15909923/2000000000) pt282.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9151157193/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2269757879/2500000000) := sin_encl2 _ (8783/2048) (iadd (-9151157193/10000000000) (-2269757879/2500000000) (imul_py (-4557633957/5000000000) (-1822984159/2000000000) pt282.2 hd38.1 (by norm_num)) (imul_nx (-35889279/10000000000) (35889279/10000000000) pt282.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-335215659/5000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-127172057/2000000000) := imul_px (-335215659/5000000000) (-127172057/2000000000) hp38 hc38 (by norm_num)
  have hi38 : (-731785061/5000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-715772873/5000000000) := imul_px (-731785061/5000000000) (-715772873/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-45751119443/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-11100594047/2500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (307965753/500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (9424303/12500000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp230 rp231 h1 h2
  have hx39 : (4519481/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4537799/1048576) := imul_nn (4519481/1048576) (4537799/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8845/2048) (9159/1048576) (by norm_num) hx39
  have hc39 : (-15294079/39062500) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-750759607/2000000000) := cos_encl2 _ (8845/2048) (isub (-15294079/39062500) (-750759607/2000000000) (imul_py (-3834614271/10000000000) (-958616997/2500000000) pt283.1 hd39.1 (by norm_num)) (imul_nx (-80669953/10000000000) (80669953/10000000000) pt283.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-1853812629/2000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9201722393/10000000000) := sin_encl2 _ (8845/2048) (iadd (-1853812629/2000000000) (-9201722393/10000000000) (imul_py (-9235568927/10000000000) (-9235216611/10000000000) pt283.2 hd39.1 (by norm_num)) (imul_nx (-16747109/5000000000) (16747109/5000000000) pt283.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-618039623/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-292063967/5000000000) := imul_px (-618039623/10000000000) (-292063967/5000000000) hp39 hc39 (by norm_num)
  have hi39 : (-292630009/2000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-286375721/2000000000) := imul_px (-292630009/2000000000) (-286375721/2000000000) hp39 hs39 (by norm_num)
  have hS39 : (-23184579533/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-22493252061/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (939233003/2000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (1221512759/2000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp232 rp233 h1 h2
  have hx40 : (4550585/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4569159/1048576) := imul_nn (4550585/1048576) (4569159/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4453/1024) (9287/1048576) (by norm_num) hx40
  have hc40 : (-182032187/500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1737479613/5000000000) := cos_encl2 _ (4453/1024) (isub (-182032187/500000000) (-1737479613/5000000000) (imul_py (-444733907/1250000000) (-355773171/1000000000) pt284.1 hd40.1 (by norm_num)) (imul_nx (-20693121/2500000000) (20693121/2500000000) pt284.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-1875436299/2000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-372551697/400000000) := sin_encl2 _ (4453/1024) (iadd (-1875436299/2000000000) (-372551697/400000000) (imul_py (-1869134047/2000000000) (-1869060737/2000000000) pt284.2 hd40.1 (by norm_num)) (imul_nx (-1575563/500000000) (1575563/500000000) pt284.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-567401681/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-266915147/5000000000) := imul_px (-567401681/10000000000) (-266915147/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-365363169/2500000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-143080371/1000000000) := imul_px (-365363169/2500000000) (-143080371/1000000000) hp40 hs40 (by norm_num)
  have hS40 : (-46936560747/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-2845020901/625000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (3234712339/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (935352017/2000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp234 rp235 h1 h2
  have hx41 : (71585/16384) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (71871/16384) := imul_nn (71585/16384) (71871/16384) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4483/1024) (143/16384) (by norm_num) hx41
  have hc41 : (-3365028619/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1600007899/5000000000) := cos_encl2 _ (4483/1024) (isub (-3365028619/10000000000) (-1600007899/5000000000) (imul_py (-131303389/400000000) (-820614923/2500000000) pt285.1 hd41.1 (by norm_num)) (imul_nx (-41221947/5000000000) (41221947/5000000000) pt285.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2368632471/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2354217279/2500000000) := sin_encl2 _ (4483/1024) (iadd (-2368632471/2500000000) (-2354217279/2500000000) (imul_py (-4722939697/5000000000) (-4722759803/5000000000) pt285.2 hd41.1 (by norm_num)) (imul_nx (-2865049/1000000000) (2865049/1000000000) pt285.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-258980617/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-97093451/2000000000) := imul_px (-258980617/5000000000) (-97093451/2000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1458364769/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1428612199/10000000000) := imul_px (-1458364769/10000000000) (-1428612199/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-47454521981/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-46005801671/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (177634757/1000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (1624073943/5000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp236 rp237 h1 h2
  have hx42 : (576373/131072) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (578699/131072) := imul_nn (576373/131072) (578699/131072) hT hL42 (by norm_num)
  have hd42 := dtrig _ (141/32) (1163/131072) (by norm_num) hx42
  have hc42 : (-619679647/2000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-292907099/1000000000) := cos_encl2 _ (141/32) (isub (-619679647/2000000000) (-292907099/1000000000) (imul_py (-753448483/2500000000) (-3013675293/10000000000) pt286.1 hd42.1 (by norm_num)) (imul_nx (-84604303/10000000000) (84604303/10000000000) pt286.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9561784411/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9507926361/10000000000) := sin_encl2 _ (141/32) (iadd (-9561784411/10000000000) (-9507926361/10000000000) (imul_py (-476752153/500000000) (-148979183/156250000) pt286.2 hd42.1 (by norm_num)) (imul_nx (-26741351/10000000000) (26741351/10000000000) pt286.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-235582071/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-438958157/10000000000) := imul_px (-235582071/5000000000) (-438958157/10000000000) hp42 hc42 (by norm_num)
  have hi42 : (-363507981/2500000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-284976489/2000000000) := imul_px (-363507981/2500000000) (-284976489/2000000000) hp42 hs42 (by norm_num)
  have hS42 : (-47925686123/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-11611189957/2500000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (161157823/5000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (1823265441/10000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp238 rp239 h1 h2
  have hx43 : (4640207/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4658737/1048576) := imul_nn (4640207/1048576) (4658737/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9081/2048) (9265/1048576) (by norm_num) hx43
  have hc43 : (-2832239461/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-166388503/625000000) := cos_encl2 _ (9081/2048) (isub (-2832239461/10000000000) (-166388503/625000000) (imul_py (-85852543/312500000) (-2747174133/10000000000) pt287.1 hd43.1 (by norm_num)) (imul_nx (-16991617/2000000000) (16991617/2000000000) pt287.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-4819746929/5000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4795284851/5000000000) := sin_encl2 _ (9081/2048) (iadd (-4819746929/5000000000) (-4795284851/5000000000) (imul_py (-9615219449/10000000000) (-9614844111/10000000000) pt287.2 hd43.1 (by norm_num)) (imul_nx (-24274409/10000000000) (24274409/10000000000) pt287.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-425613581/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-49278469/1250000000) := imul_px (-425613581/10000000000) (-49278469/1250000000) hp43 hc43 (by norm_num)
  have hi43 : (-1448570841/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1420196059/10000000000) := imul_px (-1448570841/10000000000) (-1420196059/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-6043912463/1250000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-2341949379/500000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-225251039/2000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (201534691/5000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp240 rp241 h1 h2
  have hx44 : (1167153/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1171919/262144) := imul_nn (1167153/262144) (1171919/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (9137/2048) (2383/262144) (by norm_num) hx44
  have hc44 : (-2571427541/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-47904237/200000000) := cos_encl2 _ (9137/2048) (isub (-2571427541/10000000000) (-47904237/200000000) (imul_py (-2483371/10000000) (-2483268391/10000000000) pt288.1 hd44.1 (by norm_num)) (imul_nx (-88056541/10000000000) (88056541/10000000000) pt288.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-4854655813/5000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9663761599/10000000000) := sin_encl2 _ (9137/2048) (iadd (-4854655813/5000000000) (-9663761599/10000000000) (imul_py (-9686736731/10000000000) (-4843168247/5000000000) pt288.2 hd44.1 (by norm_num)) (imul_nx (-4514979/2000000000) (4514979/2000000000) pt288.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-190984701/5000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-70114459/2000000000) := imul_px (-190984701/5000000000) (-70114459/2000000000) hp44 hc44 (by norm_num)
  have hi44 : (-180282153/1250000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1414424819/10000000000) := imul_px (-180282153/1250000000) (-1414424819/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-24366634553/5000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-377516479/80000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-2568512419/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-1011355437/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (308011/2097152) := rpow_mid 45 (by norm_num) rp242 rp243 h1 h2
  have hx45 : (4696337/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4715247/1048576) := imul_nn (4696337/1048576) (4715247/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (9191/2048) (9455/1048576) (by norm_num) hx45
  have hc45 : (-2315030599/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-213912963/1000000000) := cos_encl2 _ (9191/2048) (isub (-2315030599/10000000000) (-213912963/1000000000) (imul_py (-445425077/2000000000) (-556758711/2500000000) pt289.1 hd45.1 (by norm_num)) (imul_nx (-43952607/5000000000) (43952607/5000000000) pt289.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-610557723/625000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-2432090827/2500000000) := sin_encl2 _ (9191/2048) (iadd (-610557723/625000000) (-2432090827/2500000000) (imul_py (-9748841599/10000000000) (-9748445277/10000000000) pt289.2 hd45.1 (by norm_num)) (imul_nx (-20081969/10000000000) (20081969/10000000000) pt289.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-85002767/2500000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-15476927/500000000) := imul_px (-85002767/2500000000) (-15476927/500000000) hp45 hc45 (by norm_num)
  have hi45 : (-358693113/2500000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1407723653/10000000000) := imul_px (-358693113/2500000000) (-1407723653/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-24536640087/5000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-9499819683/2000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-4003284871/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-241907909/1000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (609237/4194304) := rpow_mid 46 (by norm_num) rp244 rp245 h1 h2
  have hx46 : (4723453/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4742403/1048576) := imul_nn (4723453/1048576) (4742403/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (2311/512) (9475/1048576) (by norm_num) hx46
  have hc46 : (-2062700859/10000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-942727729/5000000000) := cos_encl2 _ (2311/512) (isub (-2062700859/10000000000) (-942727729/5000000000) (imul_py (-246764807/1250000000) (-1974037861/10000000000) pt290.1 hd46.1 (by norm_num)) (imul_nx (-88582403/10000000000) (88582403/10000000000) pt290.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-9821044693/10000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9784967949/10000000000) := sin_encl2 _ (2311/512) (iadd (-9821044693/10000000000) (-9784967949/10000000000) (imul_py (-9803206431/10000000000) (-9802806211/10000000000) pt290.2 hd46.1 (by norm_num)) (imul_nx (-8919131/5000000000) (8919131/5000000000) pt290.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-149807177/5000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-67450719/2500000000) := imul_px (-149807177/5000000000) (-67450719/2500000000) hp46 hc46 (by norm_num)
  have hi46 : (-1426540329/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1400198813/10000000000) := imul_px (-1426540329/10000000000) (-1400198813/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-771451477/156250000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-47768901291/10000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-13574563/25000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-3819277903/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (593673/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2410681/16777216) := rpow_mid 47 (by norm_num) rp298 rp299 h1 h2
  have hx47 : (4749985/1048576) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (4769119/1048576) := imul_nn (4749985/1048576) (4769119/1048576) hT hL47 (by norm_num)
  have hd47 := dtrig _ (581/128) (9567/1048576) (by norm_num) hx47
  have hc47 : (-907235157/5000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1634656611/10000000000) := cos_encl2 _ (581/128) (isub (-907235157/5000000000) (-1634656611/10000000000) (imul_py (-862299677/5000000000) (-1724527571/10000000000) pt291.1 hd47.1 (by norm_num)) (imul_nx (-1123387/125000000) (1123387/125000000) pt291.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-9865900237/10000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1966804089/2000000000) := sin_encl2 _ (581/128) (iadd (-9865900237/10000000000) (-1966804089/2000000000) (imul_py (-9850165333/10000000000) (-9849755349/10000000000) pt291.2 hd47.1 (by norm_num)) (imul_nx (-1966863/1250000000) (1966863/1250000000) pt291.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-13035861/500000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-115686833/5000000000) := imul_px (-13035861/500000000) (-115686833/5000000000) hp47 hc47 (by norm_num)
  have hi47 : (-1417609349/10000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-1391933541/10000000000) := imul_px (-1417609349/10000000000) (-1391933541/10000000000) hp47 hs47 (by norm_num)
  have hS47 : (-12408402937/2500000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-48000274957/10000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-6847434549/10000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-1302802861/2500000000) := SI_step 46 hI46 hi47 (by norm_num)
  have e1 := imul_nx (2362513533/1000000000) (24622924579/10000000000) hM hS47 (by norm_num)
  have e2 := imul_px (-4044266031/5000000000) (-1532828991/2500000000) hT hI47 (by norm_num)
  have e3 := icmul (-612685467/500000000) (-5437281151/5000000000) (((47:ℕ)):ℝ) (by positivity) hr47 (by norm_num)
  have hPR : (410361741/1250000000) ≤ PRe 47 σ t ∧ PRe 47 σ t ≤ (7617046313/10000000000) := iadd (410361741/1250000000) (7617046313/10000000000) (iadd (3884150817/2500000000) (3698321723/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-29314851939/5000000000) (-3529707719/625000000) hT hS47 (by norm_num)
  have f2 := imul_nx (641223283/2500000000) (849242371/2500000000) hM hI47 (by norm_num)
  have f3 := icmul (-66627639403/10000000000) (-65420876427/10000000000) (((47:ℕ)):ℝ) (by positivity) hi47 (by norm_num)
  have hPI : (678840613/2000000000) ≤ PIm 47 σ t ∧ PIm 47 σ t ≤ (7587422767/10000000000) := isub (678840613/2000000000) (7587422767/10000000000) (isub (-31013336681/5000000000) (-14760054159/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (410361741/1250000000)^2 ≤ PRe 47 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (678840613/2000000000)^2 ≤ PIm 47 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 47 σ t (129/256) (65/128) (189/160) (2410681/16777216) (410361741/1250000000) (678840613/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp47.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨40, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp300 rp301 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (961455487/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (604691601/1250000000) := imul_nn (961455487/2000000000) (604691601/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2545535557/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2560570039/5000000000) := imul_nn (2545535557/5000000000) (2560570039/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2961455487/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1854691601/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2545535557/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2560570039/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp302 rp303 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (782506939/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (200048719/1250000000) := imul_nn (782506939/5000000000) (200048719/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2736176383/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5504167921/10000000000) := imul_nn (2736176383/5000000000) (5504167921/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16372291313/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (12842127/7812500) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (264085597/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10625307999/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp304 rp305 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-299059863/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-33046851/1250000000) := imul_px (-299059863/10000000000) (-33046851/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4910426069/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2469511099/5000000000) := imul_nn (4910426069/10000000000) (2469511099/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (321464629/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2021693469/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15473849949/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15564330197/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp306 rp307 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-700493853/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-135921687/1000000000) := imul_px (-700493853/5000000000) (-135921687/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (1040474869/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2099569243/5000000000) := imul_nn (1040474869/2500000000) (2099569243/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (458507617/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7407165441/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (785429977/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19763468683/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp308 rp309 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-257641581/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1008613639/5000000000) := imul_px (-257641581/1250000000) (-1008613639/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3433963937/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3475657053/10000000000) := imul_nn (3433963937/10000000000) (3475657053/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1576388887/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3199275901/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11534856681/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2904890717/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp310 rp311 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-306537039/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1203469677/5000000000) := imul_px (-306537039/1250000000) (-1203469677/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2779554811/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1412088683/5000000000) := imul_nn (2779554811/10000000000) (1412088683/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (158731481/156250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (41560657/40000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25849268173/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13031651551/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp312 rp313 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-267253961/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-82138813/312500000) := imul_px (-267253961/1000000000) (-82138813/312500000) hp8 hc8 (by norm_num)
  have hi8 : (1104332797/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (281698309/1250000000) := imul_nn (1104332797/5000000000) (281698309/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (3743137587/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3880861117/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28057933767/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14158444787/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp314 rp315 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2782563173/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2740732431/10000000000) := imul_px (-2782563173/10000000000) (-2740732431/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (428859563/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1759128277/10000000000) := imul_nn (428859563/2500000000) (1759128277/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4703712001/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5020989803/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29773372019/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30076017851/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp316 rp317 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-70500293/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2780296749/10000000000) := imul_px (-70500293/250000000) (-2780296749/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1290034513/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (333194799/2500000000) := imul_nn (1290034513/10000000000) (333194799/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1883700281/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1120346527/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7765851633/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31408797047/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp318 rp319 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-70217181/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1385736489/5000000000) := imul_px (-70217181/250000000) (-1385736489/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (923059659/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (964527229/10000000000) := imul_nn (923059659/10000000000) (964527229/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-924986959/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-132694981/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31986466191/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8093331069/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp320 rp321 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2764501819/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2730322807/10000000000) := imul_px (-2764501819/10000000000) (-2730322807/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (75684391/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (322175427/5000000000) := imul_nn (75684391/1250000000) (322175427/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1844744389/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3261102731/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32591941319/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3301767513/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp322 rp323 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-269773357/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2666529869/10000000000) := imul_px (-269773357/1000000000) (-2666529869/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (16612867/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (368525403/10000000000) := imul_nn (16612867/500000000) (368525403/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1596805587/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-29638163/50000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32924198659/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33386200533/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp324 rp325 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2616377283/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-161754213/625000000) := imul_px (-2616377283/10000000000) (-161754213/625000000) hp14 hc14 (by norm_num)
  have hi14 : (47377563/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (129135593/10000000000) := imul_nn (47377563/5000000000) (129135593/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9003599631/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1064462501/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6603790757/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16757668063/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp326 rp327 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-101069197/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1249423703/5000000000) := imul_px (-101069197/400000000) (-1249423703/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-56352817/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-39504127/5000000000) := imul_px (-56352817/5000000000) (-39504127/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2882582389/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5507273707/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32906248151/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (522442623/156250000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp328 rp329 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-608088827/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-120119067/500000000) := imul_px (-608088827/2500000000) (-120119067/500000000) hp16 hc16 (by norm_num)
  have hi16 : (-295299717/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-51948157/2000000000) := imul_px (-295299717/10000000000) (-51948157/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-218166951/156250000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6708464377/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16305474217/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33176587087/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp330 rp331 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-466943967/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1151550851/5000000000) := imul_px (-466943967/2000000000) (-1151550851/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-22618337/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-416046723/10000000000) := imul_px (-22618337/500000000) (-416046723/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-16297404699/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1965003807/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16079290847/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8190135091/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp332 rp333 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1117660131/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1101163681/5000000000) := imul_px (-1117660131/5000000000) (-1101163681/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-118191733/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-553909793/10000000000) := imul_px (-118191733/2000000000) (-553909793/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-18532724961/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8961178909/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (31567623029/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32206630571/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp334 rp335 h1 h2
  have hx19 : (1809063/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1816409/524288) := imul_nn (1809063/524288) (1816409/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7081/2048) (3673/524288) (by norm_num) hx19
  have hc19 : (-9526854603/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4741544157/5000000000) := cos_encl2 _ (7081/2048) (isub (-9526854603/10000000000) (-4741544157/5000000000) (imul_py (-4752544043/5000000000) (-9504854831/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-21766517/10000000000) (21766517/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-396695727/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1520155069/5000000000) := sin_encl2 _ (7081/2048) (iadd (-396695727/1250000000) (-1520155069/5000000000) (imul_py (-31069761/100000000) (-1553449927/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-16647429/2500000000) (16647429/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-133494311/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-210178017/1000000000) := imul_px (-133494311/625000000) (-210178017/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-711509517/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-33691891/500000000) := imul_px (-711509517/10000000000) (-33691891/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-20668633937/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-5006034497/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3857014189/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (31532792751/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp336 rp337 h1 h2
  have hx20 : (3681015/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3695881/1048576) := imul_nn (3681015/1048576) (3695881/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1801/512) (7433/1048576) (by norm_num) hx20
  have hc20 : (-9327491/10000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1855039937/2000000000) := cos_encl2 _ (1801/512) (isub (-9327491/10000000) (-1855039937/2000000000) (imul_py (-9301462191/10000000000) (-4650614247/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-26028809/10000000000) (26028809/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3737828313/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3605866227/10000000000) := sin_encl2 _ (1801/512) (iadd (-3737828313/10000000000) (-3605866227/10000000000) (imul_py (-1835946699/5000000000) (-1835900571/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13186983/2000000000) (13186983/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2037444839/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1001224653/5000000000) := imul_px (-2037444839/10000000000) (-1001224653/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-816470261/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-778480741/10000000000) := imul_px (-816470261/10000000000) (-778480741/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2838259847/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11013293647/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (30039643251/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3075431201/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp338 rp339 h1 h2
  have hx21 : (1870315/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1878037/524288) := imul_nn (1870315/524288) (1878037/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7321/2048) (3861/524288) (by norm_num) hx21
  have hc21 : (-9107538333/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9045476551/10000000000) := cos_encl2 _ (7321/2048) (isub (-9107538333/10000000000) (-9045476551/10000000000) (imul_py (-1815326101/2000000000) (-9076384379/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-7726957/2500000000) (7726957/2500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2131919587/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2065019897/5000000000) := sin_encl2 _ (7321/2048) (iadd (-2131919587/5000000000) (-2065019897/5000000000) (imul_py (-1049249097/2500000000) (-209844129/500000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-33421393/5000000000) (33421393/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1940715053/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1904700943/10000000000) := imul_px (-1940715053/10000000000) (-1904700943/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-28393021/312500000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-217415043/2500000000) := imul_px (-28393021/312500000) (-217415043/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-24646793829/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23931288237/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (29131066579/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (14942325919/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp340 rp341 h1 h2
  have hx22 : (3797925/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3813467/1048576) := imul_nn (3797925/1048576) (3813467/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7433/2048) (7771/1048576) (by norm_num) hx22
  have hc22 : (-2217096619/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8798675327/10000000000) := cos_encl2 _ (7433/2048) (isub (-2217096619/2500000000) (-8798675327/10000000000) (imul_py (-1766730439/2000000000) (-1104176201/1250000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34734281/10000000000) (34734281/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1188079749/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4621257839/10000000000) := sin_encl2 _ (7433/2048) (iadd (-1188079749/2500000000) (-4621257839/10000000000) (imul_py (-1171713193/2500000000) (-4686724063/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-4091639/625000000) (4091639/625000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-115352227/625000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1809147877/10000000000) := imul_px (-115352227/625000000) (-1809147877/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-989024249/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-950204263/10000000000) := imul_px (-989024249/10000000000) (-950204263/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26492429461/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12870218057/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (2814204233/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1157377903/400000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp342 rp343 h1 h2
  have hx23 : (3852653/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3868307/1048576) := imul_nn (3852653/1048576) (3868307/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1885/512) (7827/1048576) (by norm_num) hx23
  have hc23 : (-172304409/200000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8538220941/10000000000) := cos_encl2 _ (1885/512) (isub (-172304409/200000000) (-8538220941/10000000000) (imul_py (-4288420083/5000000000) (-343064049/400000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-9595071/2500000000) (9595071/2500000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-650724051/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5077607079/10000000000) := sin_encl2 _ (1885/512) (iadd (-650724051/1250000000) (-5077607079/10000000000) (imul_py (-2570885683/5000000000) (-5141628121/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-32010521/5000000000) (32010521/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1752929077/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-429027737/2500000000) := imul_px (-1752929077/10000000000) (-429027737/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-1059216643/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-510278263/5000000000) := imul_px (-1059216643/10000000000) (-510278263/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-14122679269/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13728273531/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (27082825687/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (27913891049/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp344 rp345 h1 h2
  have hx24 : (488149/131072) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (490155/131072) := imul_nn (488149/131072) (490155/131072) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7643/2048) (1003/131072) (by norm_num) hx24
  have hc24 : (-1670021089/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-413233511/500000000) := cos_encl2 _ (7643/2048) (isub (-1670021089/2000000000) (-413233511/500000000) (imul_py (-166150189/200000000) (-1661453243/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8519199/2000000000) (8519199/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-703751791/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2751354263/5000000000) := sin_encl2 _ (7643/2048) (iadd (-703751791/1250000000) (-2751354263/5000000000) (imul_py (-5566442917/10000000000) (-5566279937/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-63571411/10000000000) (63571411/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-66506457/400000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1625343691/10000000000) := imul_px (-66506457/400000000) (-1625343691/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1121040651/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-33817867/312500000) := imul_px (-1121040651/10000000000) (-33817867/312500000) hp24 hs24 (by norm_num)
  have hS24 : (-29908019963/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-29081890753/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (6490446259/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (5366343861/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp346 rp347 h1 h2
  have hx25 : (1977677/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1985715/524288) := imul_nn (1977677/524288) (1985715/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7741/2048) (4019/524288) (by norm_num) hx25
  have hc25 : (-8077406371/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7985835173/10000000000) := cos_encl2 _ (7741/2048) (isub (-8077406371/10000000000) (-7985835173/10000000000) (imul_py (-8031738763/10000000000) (-8031502781/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-5708451/1250000000) (5708451/1250000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3009507589/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5895703399/10000000000) := sin_encl2 _ (7741/2048) (iadd (-3009507589/5000000000) (-5895703399/10000000000) (imul_py (-5957446807/10000000000) (-595727177/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-61568371/10000000000) (61568371/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-787681899/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1538041009/10000000000) := imul_px (-787681899/5000000000) (-1538041009/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1173908823/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-567744851/5000000000) := imul_px (-1173908823/10000000000) (-567744851/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-31483383761/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15309965881/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (24787876213/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (25696229603/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp348 rp349 h1 h2
  have hx26 : (1000869/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1004891/262144) := imul_nn (1000869/262144) (1004891/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7835/2048) (2011/262144) (by norm_num) hx26
  have hc26 : (-3899209611/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-770123003/1000000000) := cos_encl2 _ (7835/2048) (isub (-3899209611/5000000000) (-770123003/1000000000) (imul_py (-7749938647/10000000000) (-1549942121/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-1939223/400000000) (1939223/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-637914011/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6260049073/10000000000) := sin_encl2 _ (7835/2048) (iadd (-637914011/1000000000) (-6260049073/10000000000) (imul_py (-631968757/1000000000) (-6319501613/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-2972627/500000000) (2972627/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1490959353/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-726877827/5000000000) := imul_px (-1490959353/10000000000) (-726877827/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-152451387/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1181704961/10000000000) := imul_px (-152451387/1250000000) (-1181704961/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16487171557/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-4009210927/1250000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (23568265117/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (12257262321/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp350 rp351 h1 h2
  have hx27 : (1012481/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1016575/262144) := imul_nn (1012481/262144) (1016575/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3963/1024) (2047/262144) (by norm_num) hx27
  have hc27 : (-469597699/625000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-463085001/625000000) := cos_encl2 _ (3963/1024) (isub (-469597699/625000000) (-463085001/625000000) (imul_py (-466348459/625000000) (-466334241/625000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-81231/15625000) (81231/15625000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3357979697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3299613113/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3357979697/5000000000) (-3299613113/5000000000) (imul_py (-66576943/100000000) (-166437283/250000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-29132547/5000000000) (29132547/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1409230193/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-342976701/2500000000) := imul_px (-1409230193/10000000000) (-342976701/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-629816541/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1221903557/10000000000) := imul_px (-629816541/5000000000) (-1221903557/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34383573307/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-1672279711/500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (4461726407/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4658524217/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp352 rp353 h1 h2
  have hx28 : (255895/65536) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (256937/65536) := imul_nn (255895/65536) (256937/65536) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8013/2048) (521/65536) (by norm_num) hx28
  have hc28 : (-1806876447/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7116481363/10000000000) := cos_encl2 _ (8013/2048) (isub (-1806876447/2500000000) (-7116481363/10000000000) (imul_py (-1434421379/2000000000) (-112060629/156250000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-55398893/10000000000) (55398893/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1756395229/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6911326659/10000000000) := sin_encl2 _ (8013/2048) (iadd (-1756395229/2500000000) (-6911326659/10000000000) (imul_py (-6968563891/10000000000) (-1742085921/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2280681/400000000) (2280681/400000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-665386367/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-323345683/2500000000) := imul_px (-665386367/5000000000) (-323345683/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (-1293593087/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1256096953/10000000000) := imul_px (-1293593087/10000000000) (-1256096953/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35714346041/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-4342372119/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (5253759737/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5509131033/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp354 rp355 h1 h2
  have hx29 : (4137733/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4154619/1048576) := imul_nn (4137733/1048576) (4154619/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4049/1024) (8443/1048576) (by norm_num) hx29
  have hc29 : (-3467624363/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3409055119/5000000000) := cos_encl2 _ (4049/1024) (isub (-3467624363/5000000000) (-3409055119/5000000000) (imul_py (-6876790943/10000000000) (-6876568021/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-58457783/10000000000) (58457783/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7315518861/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3602270713/5000000000) := sin_encl2 _ (4049/1024) (iadd (-7315518861/10000000000) (-3602270713/5000000000) (imul_py (-3630073909/5000000000) (-7259912469/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-55371043/10000000000) (55371043/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-156800867/1250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1217102553/10000000000) := imul_px (-156800867/1250000000) (-1217102553/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-661593979/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1286084481/10000000000) := imul_px (-661593979/5000000000) (-1286084481/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36968752977/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-7191215901/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1969185099/1000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (20750439651/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp356 rp357 h1 h2
  have hx30 : (4179187/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4196109/1048576) := imul_nn (4179187/1048576) (4196109/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8179/2048) (8461/1048576) (by norm_num) hx30
  have hc30 : (-1329014817/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3261699203/5000000000) := cos_encl2 _ (8179/2048) (isub (-1329014817/2000000000) (-3261699203/5000000000) (imul_py (-3292171711/5000000000) (-6584129069/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-60730663/10000000000) (60730663/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3789755517/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7473007373/10000000000) := sin_encl2 _ (8179/2048) (iadd (-3789755517/5000000000) (-7473007373/10000000000) (imul_py (-3763190857/5000000000) (-7526136693/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-1328233/250000000) (1328233/250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-590703517/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1144465881/10000000000) := imul_px (-590703517/5000000000) (-1144465881/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-134753767/1000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-327766351/2500000000) := imul_px (-134753767/1000000000) (-327766351/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-38150160011/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-18550272693/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (458607833/250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (19439374247/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp358 rp359 h1 h2
  have hx31 : (4219629/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4236563/1048576) := imul_nn (4219629/1048576) (4236563/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4129/1024) (8467/1048576) (by norm_num) hx31
  have hc31 : (-3175985981/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6226209153/10000000000) := cos_encl2 _ (4129/1024) (isub (-3175985981/5000000000) (-6226209153/10000000000) (imul_py (-251567723/400000000) (-157224701/250000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-62778887/10000000000) (62778887/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7825489541/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7723668621/10000000000) := sin_encl2 _ (4129/1024) (iadd (-7825489541/10000000000) (-7723668621/10000000000) (imul_py (-7774705813/10000000000) (-7774452349/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-3173983/625000000) (3173983/625000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1110649031/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1074151799/10000000000) := imul_px (-1110649031/10000000000) (-1074151799/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1368295141/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-333123749/2500000000) := imul_px (-1368295141/10000000000) (-333123749/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-19630404521/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-7634939437/2000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (16976018179/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (18106879251/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp360 rp361 h1 h2
  have hx32 : (1064571/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1068933/262144) := imul_nn (1064571/262144) (1068933/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4167/1024) (2181/262144) (by norm_num) hx32
  have hc32 : (-606299607/1000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1185925227/2000000000) := cos_encl2 _ (4167/1024) (isub (-606299607/1000000000) (-1185925227/2000000000) (imul_py (-5996414871/10000000000) (-2998103667/5000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-66581199/10000000000) (66581199/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-4026288447/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3976260659/5000000000) := sin_encl2 _ (4167/1024) (iadd (-4026288447/5000000000) (-3976260659/5000000000) (imul_py (-8002687593/10000000000) (-8002410619/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-49889301/10000000000) (49889301/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-521583329/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1006499107/10000000000) := imul_px (-521583329/5000000000) (-1006499107/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1385483287/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-53994673/400000000) := imul_px (-1385483287/10000000000) (-53994673/400000000) hp32 hs32 (by norm_num)
  have hS32 : (-403039757/100000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-9795299073/2500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (3897633723/2500000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (8378506213/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp362 rp363 h1 h2
  have hx33 : (4296097/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4313695/1048576) := imul_nn (4296097/1048576) (4313695/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (1051/256) (8799/1048576) (by norm_num) hx33
  have hc33 : (-5772331709/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1408568973/2500000000) := cos_encl2 _ (1051/256) (isub (-5772331709/10000000000) (-1408568973/2500000000) (imul_py (-5703404203/10000000000) (-2851601699/5000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-34463753/5000000000) (34463753/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8261943711/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8165935643/10000000000) := sin_encl2 _ (1051/256) (iadd (-8261943711/10000000000) (-8165935643/10000000000) (imul_py (-8214084277/10000000000) (-8213795077/10000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-23929717/5000000000) (23929717/5000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-977757853/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-94142477/1000000000) := imul_px (-977757853/10000000000) (-94142477/1000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1399465719/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-21319327/156250000) := imul_px (-1399465719/10000000000) (-21319327/156250000) hp33 hs33 (by norm_num)
  have hS33 : (-41281733553/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-20061310531/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (14191069173/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (7696287749/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp364 rp365 h1 h2
  have hx34 : (4332995/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4350525/1048576) := imul_nn (4332995/1048576) (4350525/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (265/64) (8765/1048576) (by norm_num) hx34
  have hc34 : (-2740728751/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2670339779/5000000000) := cos_encl2 _ (265/64) (isub (-2740728751/5000000000) (-2670339779/5000000000) (imul_py (-5411163053/10000000000) (-5410974007/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-70294449/10000000000) (70294449/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4227354663/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2090988047/2500000000) := sin_encl2 _ (265/64) (iadd (-4227354663/5000000000) (-2090988047/2500000000) (imul_py (-1681895531/2000000000) (-8409183859/10000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-45231671/10000000000) (45231671/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-57157373/625000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-878839733/10000000000) := imul_px (-57157373/625000000) (-878839733/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-176321343/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1376336743/10000000000) := imul_px (-176321343/1250000000) (-1376336743/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42196251521/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-8200292159/2000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (12780498429/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (2803247751/2000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp366 rp367 h1 h2
  have hx35 : (4368811/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4386389/1048576) := imul_nn (4368811/1048576) (4386389/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4275/1024) (8789/1048576) (by norm_num) hx35
  have hc35 : (-5192620899/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1262112409/2500000000) := cos_encl2 _ (4275/1024) (isub (-5192620899/10000000000) (-1262112409/2500000000) (imul_py (-2560312603/5000000000) (-5120445329/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-71995693/10000000000) (71995693/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-345296083/400000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1709251957/2000000000) := sin_encl2 _ (4275/1024) (iadd (-345296083/400000000) (-1709251957/2000000000) (imul_py (-1717896359/2000000000) (-1717836013/2000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-1073007/250000000) (1073007/250000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-6829359/80000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-409259787/5000000000) := imul_px (-6829359/80000000) (-409259787/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1419171887/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-692814767/5000000000) := imul_px (-1419171887/10000000000) (-692814767/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-10762480349/2500000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-41819980369/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (5680663271/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (12630609221/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp368 rp369 h1 h2
  have hx36 : (1100857/262144) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (1105351/262144) := imul_nn (1100857/262144) (1105351/262144) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4309/1024) (2247/262144) (by norm_num) hx36
  have hc36 : (-2453849969/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-14866993/31250000) := cos_encl2 _ (4309/1024) (isub (-2453849969/5000000000) (-14866993/31250000) (imul_py (-4832657617/10000000000) (-4832480081/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-75042321/10000000000) (75042321/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8796160753/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4356495839/5000000000) := sin_encl2 _ (4309/1024) (iadd (-8796160753/10000000000) (-4356495839/5000000000) (imul_py (-350189481/400000000) (-4377207703/5000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-2588983/625000000) (2588983/625000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-397684437/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-380148751/5000000000) := imul_px (-397684437/5000000000) (-380148751/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-356388561/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1392444031/10000000000) := imul_px (-356388561/2500000000) (-1392444031/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-4384529027/1000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42580277871/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (4967886149/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1123816519/1000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp370 rp371 h1 h2
  have hx37 : (4437095/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4455321/1048576) := imul_nn (4437095/1048576) (4455321/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2171/512) (9113/1048576) (by norm_num) hx37
  have hc37 : (-4625461843/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4470490609/10000000000) := cos_encl2 _ (2171/512) (isub (-4625461843/10000000000) (-4470490609/10000000000) (imul_py (-2274031053/5000000000) (-2273945173/5000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-77399737/10000000000) (77399737/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-559089421/625000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4433020747/5000000000) := sin_encl2 _ (2171/512) (iadd (-559089421/625000000) (-4433020747/5000000000) (imul_py (-8905904283/10000000000) (-8905567947/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-39526453/10000000000) (39526453/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-369635039/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-140898553/2000000000) := imul_px (-369635039/5000000000) (-140898553/2000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1429714373/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-698587989/5000000000) := imul_px (-1429714373/10000000000) (-698587989/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-11146140087/2500000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-10821192659/2500000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (340242317/400000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (2460247303/2500000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1322685/8388608) := rpow_mid 38 (by norm_num) rp372 rp373 h1 h2
  have hx38 : (4469865/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4488087/1048576) := imul_nn (4469865/1048576) (4488087/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2187/512) (9111/1048576) (by norm_num) hx38
  have hc38 : (-2173078519/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-837767309/2000000000) := cos_encl2 _ (2187/512) (isub (-2173078519/5000000000) (-837767309/2000000000) (imul_py (-213378867/500000000) (-4267416243/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-39289849/5000000000) (39289849/5000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9080740527/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1801247561/2000000000) := sin_encl2 _ (2187/512) (iadd (-9080740527/10000000000) (-1801247561/2000000000) (imul_py (-452182993/500000000) (-1130414809/1250000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-37080667/10000000000) (37080667/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-171321533/2500000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-635899/9765625) := imul_px (-171321533/2500000000) (-635899/9765625) hp38 hc38 (by norm_num)
  have hi38 : (-357954481/2500000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-350008107/2500000000) := imul_px (-357954481/2500000000) (-350008107/2500000000) hp38 hs38 (by norm_num)
  have hS38 : (-565873081/125000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-10983982803/2500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (7074240001/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (527559799/625000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2610705/16777216) := rpow_mid 39 (by norm_num) rp374 rp375 h1 h2
  have hx39 : (281353/65536) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (282487/65536) := imul_nn (281353/65536) (282487/65536) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4405/1024) (567/65536) (by norm_num) hx39
  have hc39 : (-1017801531/2500000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3912406589/10000000000) := cos_encl2 _ (4405/1024) (isub (-1017801531/2500000000) (-3912406589/10000000000) (imul_py (-1995940529/5000000000) (-798346331/2000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-39662533/5000000000) (39662533/5000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9203227199/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4566905333/5000000000) := sin_encl2 _ (4405/1024) (iadd (-9203227199/10000000000) (-4566905333/5000000000) (imul_py (-2292172627/2500000000) (-9168347357/10000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-34536691/10000000000) (34536691/10000000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-158380243/2500000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-300079261/5000000000) := imul_px (-158380243/2500000000) (-300079261/5000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1432115511/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1401115703/10000000000) := imul_px (-1432115511/10000000000) (-1401115703/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-11475841863/2500000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-22268044867/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (564212449/1000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (7039841081/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2577355/16777216) := rpow_mid 40 (by norm_num) rp376 rp377 h1 h2
  have hx40 : (4532877/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4551027/1048576) := imul_nn (4532877/1048576) (4551027/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8871/2048) (9075/1048576) (by norm_num) hx40
  have hc40 : (-949351237/2500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3636575797/10000000000) := cos_encl2 _ (8871/2048) (isub (-949351237/2500000000) (-3636575797/10000000000) (imul_py (-3717059977/10000000000) (-58076887/156250000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-80344971/10000000000) (80344971/10000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-186313493/200000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4625493839/5000000000) := sin_encl2 _ (8871/2048) (iadd (-186313493/200000000) (-4625493839/5000000000) (imul_py (-9283505003/10000000000) (-371326293/400000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-32169647/10000000000) (32169647/10000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-291683097/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-275332843/5000000000) := imul_px (-291683097/5000000000) (-275332843/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1431095639/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1400823677/10000000000) := imul_px (-1431095639/10000000000) (-1400823677/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-23243366823/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-2254337771/500000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (4211028851/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (1409754351/2500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have e1 := imul_nx (11007508647/5000000000) (22880189217/10000000000) hM hS40 (by norm_num)
  have e2 := imul_nn (2467399717/5000000000) (1326931283/2000000000) hT hI40 (by norm_num)
  have e3 := icmul (-291683097/125000000) (-275332843/125000000) (((40:ℕ)):ℝ) (by positivity) hr40 (by norm_num)
  have hPR : (451896121/1250000000) ≤ PRe 40 σ t ∧ PRe 40 σ t ≤ (468013637/625000000) := iadd (451896121/1250000000) (468013637/625000000) (iadd (3368727091/1250000000) (461169463/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13673636889/2500000000) (-52836041507/10000000000) hT hS40 (by norm_num)
  have f2 := imul_py (-2775453879/10000000000) (-2056166431/10000000000) hM hI40 (by norm_num)
  have f3 := icmul (-1431095639/250000000) (-1400823677/250000000) (((40:ℕ)):ℝ) (by positivity) hi40 (by norm_num)
  have hPI : (678913191/2000000000) ≤ PIm 40 σ t ∧ PIm 40 σ t ≤ (1795809483/2500000000) := isub (678913191/2000000000) (1795809483/2500000000) (isub (-421107049/80000000) (-12515146907/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (451896121/1250000000)^2 ≤ PRe 40 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (678913191/2000000000)^2 ≤ PIm 40 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 40 σ t (65/128) (131/256) (753/640) (2577355/16777216) (451896121/1250000000) (678913191/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp40.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨35, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp378 rp379 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1198569721/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4824452563/10000000000) := imul_nn (1198569721/2500000000) (4824452563/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1269326301/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1021458597/2000000000) := imul_nn (1269326301/2500000000) (1021458597/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3698569721/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14824452563/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1269326301/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1021458597/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp380 rp381 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (779156023/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (398384113/2500000000) := imul_nn (779156023/5000000000) (398384113/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5448918601/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5480597589/10000000000) := imul_nn (5448918601/10000000000) (5480597589/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1635259093/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3283597803/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2105244761/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5293945287/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp382 rp383 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-37180593/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1643419/62500000) := imul_px (-37180593/1250000000) (-1643419/62500000) hp4 hc4 (by norm_num)
  have hi4 : (4883907097/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4912348231/10000000000) := imul_nn (4883907097/10000000000) (4912348231/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8027573093/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (646201679/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7705065451/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3100047761/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp384 rp385 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-278441497/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-675349213/5000000000) := imul_px (-278441497/2000000000) (-675349213/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4135816141/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (834564359/2000000000) := imul_nn (4135816141/10000000000) (834564359/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (14662938701/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14804343549/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19545947043/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (98365303/50000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp386 rp387 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1023378519/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-400631603/2000000000) := imul_px (-1023378519/5000000000) (-400631603/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1705006783/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3451415677/10000000000) := imul_nn (1705006783/5000000000) (3451415677/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12616181663/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6400592767/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22955960609/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23124476277/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp388 rp389 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2433726383/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2388713211/10000000000) := imul_px (-2433726383/10000000000) (-2388713211/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (27585071/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (140139569/500000000) := imul_nn (27585071/100000000) (140139569/500000000) hp7 hs7 (by norm_num)
  have hS7 : (127280691/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10412472323/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25714467709/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25927267657/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp390 rp391 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2650919093/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2607178249/10000000000) := imul_px (-2650919093/10000000000) (-2607178249/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1095398883/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1117677617/5000000000) := imul_nn (1095398883/5000000000) (1117677617/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7531536187/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3902647037/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1116210619/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28162622891/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp392 rp393 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-689695761/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2717309521/10000000000) := imul_px (-689695761/2500000000) (-2717309521/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (340155547/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1744094549/10000000000) := imul_nn (340155547/2000000000) (1744094549/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4772753143/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5087984553/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2960604321/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (23364623/7812500) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp394 rp395 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2235809/8000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1377700723/5000000000) := imul_px (-2235809/8000000) (-1377700723/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (12784833/100000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1320845451/10000000000) := imul_nn (12784833/100000000) (1320845451/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1977991893/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2332583107/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3088452651/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31227562891/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp396 rp397 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-556500409/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-549126883/2000000000) := imul_px (-556500409/2000000000) (-549126883/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (457226967/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (955535009/10000000000) := imul_nn (457226967/5000000000) (955535009/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-100563769/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-103262827/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7949745111/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (321830979/100000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp398 rp399 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1368898803/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1351974297/5000000000) := imul_px (-1368898803/5000000000) (-1351974297/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (299813197/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (638126629/10000000000) := imul_nn (299813197/5000000000) (638126629/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1771153879/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1558499951/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16199303419/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32821224529/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp400 rp401 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-667709687/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1319973257/5000000000) := imul_px (-667709687/2500000000) (-1319973257/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (328944977/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (364851421/10000000000) := imul_nn (328944977/10000000000) (364851421/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3106573253/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-359809151/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6545510363/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (663721519/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp402 rp403 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-517908799/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2561525023/10000000000) := imul_px (-517908799/2000000000) (-2561525023/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (23445837/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (15976399/1250000000) := imul_nn (23445837/2500000000) (15976399/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-8802690501/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8318471439/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32821335163/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16656943571/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp404 rp405 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-100005691/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1236276679/5000000000) := imul_px (-100005691/400000000) (-1236276679/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-111519683/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-19544223/2500000000) := imul_px (-111519683/10000000000) (-19544223/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-1412854097/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10791024797/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (817745387/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (132942841/40000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp406 rp407 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-150384621/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-594125813/2500000000) := imul_px (-150384621/625000000) (-594125813/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-292118743/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-256942897/10000000000) := imul_px (-292118743/10000000000) (-256942897/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1713623339/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13167528049/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32417696737/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32978767353/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp408 rp409 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1154511619/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-569438249/2500000000) := imul_px (-1154511619/5000000000) (-569438249/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-223693931/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-205733787/5000000000) := imul_px (-223693931/5000000000) (-205733787/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-320360199/200000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3089056209/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (255762471/80000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (32567299779/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp410 rp411 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-442044877/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1088800843/5000000000) := imul_px (-442044877/2000000000) (-1088800843/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-584323989/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-54769101/1000000000) := imul_px (-584323989/10000000000) (-54769101/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3645646867/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-17622882731/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15692992443/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32019608769/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp412 rp413 h1 h2
  have hx19 : (1809063/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1816409/524288) := imul_nn (1809063/524288) (1816409/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7081/2048) (3673/524288) (by norm_num) hx19
  have hc19 : (-9526854603/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4741544157/5000000000) := cos_encl2 _ (7081/2048) (isub (-9526854603/10000000000) (-4741544157/5000000000) (imul_py (-4752544043/5000000000) (-9504854831/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-21766517/10000000000) (21766517/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-396695727/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1520155069/5000000000) := sin_encl2 _ (7081/2048) (iadd (-396695727/1250000000) (-1520155069/5000000000) (imul_py (-31069761/100000000) (-1553449927/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-16647429/2500000000) (16647429/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-527870783/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-415548927/2000000000) := imul_px (-527870783/2500000000) (-415548927/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-703372831/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-333065973/5000000000) := imul_px (-703372831/10000000000) (-333065973/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20339717467/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9850313683/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (6136522411/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (31353476823/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp414 rp415 h1 h2
  have hx20 : (3681015/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3695881/1048576) := imul_nn (3681015/1048576) (3695881/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1801/512) (7433/1048576) (by norm_num) hx20
  have hc20 : (-9327491/10000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1855039937/2000000000) := cos_encl2 _ (1801/512) (isub (-9327491/10000000) (-1855039937/2000000000) (imul_py (-9301462191/10000000000) (-4650614247/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-26028809/10000000000) (26028809/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3737828313/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3605866227/10000000000) := sin_encl2 _ (1801/512) (iadd (-3737828313/10000000000) (-3605866227/10000000000) (imul_py (-1835946699/5000000000) (-1835900571/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13186983/2000000000) (13186983/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-62929419/312500000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-494788243/2500000000) := imul_px (-62929419/312500000) (-494788243/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-806971527/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-384711979/5000000000) := imul_px (-806971527/10000000000) (-384711979/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-178827671/80000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10839890169/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1867227533/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (6116810573/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp416 rp417 h1 h2
  have hx21 : (1870315/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1878037/524288) := imul_nn (1870315/524288) (1878037/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7321/2048) (3861/524288) (by norm_num) hx21
  have hc21 : (-9107538333/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9045476551/10000000000) := cos_encl2 _ (7321/2048) (isub (-9107538333/10000000000) (-9045476551/10000000000) (imul_py (-1815326101/2000000000) (-9076384379/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-7726957/2500000000) (7726957/2500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2131919587/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2065019897/5000000000) := sin_encl2 _ (7321/2048) (iadd (-2131919587/5000000000) (-2065019897/5000000000) (imul_py (-1049249097/2500000000) (-209844129/500000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-33421393/5000000000) (33421393/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1917771973/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1882182703/10000000000) := imul_px (-1917771973/10000000000) (-1882182703/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-56114719/625000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-429689327/5000000000) := imul_px (-56114719/625000000) (-429689327/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-189618991/78125000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23561963041/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (905556407/312500000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (29724674211/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp418 rp419 h1 h2
  have hx22 : (3797925/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3813467/1048576) := imul_nn (3797925/1048576) (3813467/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7433/2048) (7771/1048576) (by norm_num) hx22
  have hc22 : (-2217096619/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8798675327/10000000000) := cos_encl2 _ (7433/2048) (isub (-2217096619/2500000000) (-8798675327/10000000000) (imul_py (-1766730439/2000000000) (-1104176201/1250000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34734281/10000000000) (34734281/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1188079749/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4621257839/10000000000) := sin_encl2 _ (7433/2048) (iadd (-1188079749/2500000000) (-4621257839/10000000000) (imul_py (-1171713193/2500000000) (-4686724063/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-4091639/625000000) (4091639/625000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-364696849/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1787434933/10000000000) := imul_px (-364696849/2000000000) (-1787434933/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-977153943/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-938800147/10000000000) := imul_px (-977153943/10000000000) (-938800147/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26094715093/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12674698987/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (28000651081/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1799117129/625000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp420 rp421 h1 h2
  have hx23 : (3852653/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3868307/1048576) := imul_nn (3852653/1048576) (3868307/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1885/512) (7827/1048576) (by norm_num) hx23
  have hc23 : (-172304409/200000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8538220941/10000000000) := cos_encl2 _ (1885/512) (isub (-172304409/200000000) (-8538220941/10000000000) (imul_py (-4288420083/5000000000) (-343064049/400000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-9595071/2500000000) (9595071/2500000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-650724051/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5077607079/10000000000) := sin_encl2 _ (1885/512) (iadd (-650724051/1250000000) (-5077607079/10000000000) (imul_py (-2570885683/5000000000) (-5141628121/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-32010521/5000000000) (32010521/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-865794887/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1695220389/10000000000) := imul_px (-865794887/5000000000) (-1695220389/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-65395141/625000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-31504159/312500000) := imul_px (-65395141/625000000) (-31504159/312500000) hp23 hs23 (by norm_num)
  have hS23 : (-27826304867/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-27044618363/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (1078173153/400000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (1736108811/625000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp422 rp423 h1 h2
  have hx24 : (488149/131072) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (490155/131072) := imul_nn (488149/131072) (490155/131072) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7643/2048) (1003/131072) (by norm_num) hx24
  have hc24 : (-1670021089/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-413233511/500000000) := cos_encl2 _ (7643/2048) (isub (-1670021089/2000000000) (-413233511/500000000) (imul_py (-166150189/200000000) (-1661453243/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8519199/2000000000) (8519199/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-703751791/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2751354263/5000000000) := sin_encl2 _ (7643/2048) (iadd (-703751791/1250000000) (-2751354263/5000000000) (imul_py (-5566442917/10000000000) (-5566279937/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-63571411/10000000000) (63571411/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1642148013/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-321058181/2000000000) := imul_px (-1642148013/10000000000) (-321058181/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-138401199/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-534410189/5000000000) := imul_px (-138401199/1250000000) (-534410189/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-368355661/125000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-7162477317/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (25847119233/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (13354460299/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp424 rp425 h1 h2
  have hx25 : (1977677/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1985715/524288) := imul_nn (1977677/524288) (1985715/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7741/2048) (4019/524288) (by norm_num) hx25
  have hc25 : (-8077406371/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7985835173/10000000000) := cos_encl2 _ (7741/2048) (isub (-8077406371/10000000000) (-7985835173/10000000000) (imul_py (-8031738763/10000000000) (-8031502781/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-5708451/1250000000) (5708451/1250000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3009507589/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5895703399/10000000000) := sin_encl2 _ (7741/2048) (iadd (-3009507589/5000000000) (-5895703399/10000000000) (imul_py (-5957446807/10000000000) (-595727177/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-61568371/10000000000) (61568371/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-388919919/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1518823273/10000000000) := imul_px (-388919919/2500000000) (-1518823273/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1159240869/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-560650911/5000000000) := imul_px (-1159240869/10000000000) (-560650911/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-7756033139/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-30168732541/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (6171969591/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3198452347/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp426 rp427 h1 h2
  have hx26 : (1000869/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1004891/262144) := imul_nn (1000869/262144) (1004891/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7835/2048) (2011/262144) (by norm_num) hx26
  have hc26 : (-3899209611/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-770123003/1000000000) := cos_encl2 _ (7835/2048) (isub (-3899209611/5000000000) (-770123003/1000000000) (imul_py (-7749938647/10000000000) (-1549942121/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-1939223/400000000) (1939223/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-637914011/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6260049073/10000000000) := sin_encl2 _ (7835/2048) (iadd (-637914011/1000000000) (-6260049073/10000000000) (imul_py (-631968757/1000000000) (-6319501613/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-2972627/500000000) (2972627/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1472104313/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-717685311/5000000000) := imul_px (-1472104313/10000000000) (-717685311/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1204187593/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1166760439/10000000000) := imul_px (-1204187593/10000000000) (-1166760439/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32496236869/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31604103163/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (23483690771/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (24420858337/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp428 rp429 h1 h2
  have hx27 : (1012481/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1016575/262144) := imul_nn (1012481/262144) (1016575/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3963/1024) (2047/262144) (by norm_num) hx27
  have hc27 : (-469597699/625000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-463085001/625000000) := cos_encl2 _ (3963/1024) (isub (-469597699/625000000) (-463085001/625000000) (imul_py (-466348459/625000000) (-466334241/625000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-81231/15625000) (81231/15625000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3357979697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3299613113/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3357979697/5000000000) (-3299613113/5000000000) (imul_py (-66576943/100000000) (-166437283/250000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-29132547/5000000000) (29132547/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-695601579/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-677178831/5000000000) := imul_px (-695601579/5000000000) (-677178831/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1243519711/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-48250929/400000000) := imul_px (-1243519711/10000000000) (-48250929/400000000) hp27 hs27 (by norm_num)
  have hS27 : (-33887440027/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-1318338433/400000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1112008553/500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2901823139/1250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp430 rp431 h1 h2
  have hx28 : (255895/65536) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (256937/65536) := imul_nn (255895/65536) (256937/65536) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8013/2048) (521/65536) (by norm_num) hx28
  have hc28 : (-1806876447/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7116481363/10000000000) := cos_encl2 _ (8013/2048) (isub (-1806876447/2500000000) (-7116481363/10000000000) (imul_py (-1434421379/2000000000) (-112060629/156250000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-55398893/10000000000) (55398893/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1756395229/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6911326659/10000000000) := sin_encl2 _ (8013/2048) (iadd (-1756395229/2500000000) (-6911326659/10000000000) (imul_py (-6968563891/10000000000) (-1742085921/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2280681/400000000) (2280681/400000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1313562987/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-25533133/200000000) := imul_px (-1313562987/10000000000) (-25533133/200000000) hp28 hc28 (by norm_num)
  have hi28 : (-1276864153/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-309963263/2500000000) := imul_px (-1276864153/10000000000) (-309963263/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (-17600501507/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-1369404699/400000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (20963306907/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1098736603/500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp432 rp433 h1 h2
  have hx29 : (4137733/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4154619/1048576) := imul_nn (4137733/1048576) (4154619/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4049/1024) (8443/1048576) (by norm_num) hx29
  have hc29 : (-3467624363/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3409055119/5000000000) := cos_encl2 _ (4049/1024) (isub (-3467624363/5000000000) (-3409055119/5000000000) (imul_py (-6876790943/10000000000) (-6876568021/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-58457783/10000000000) (58457783/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7315518861/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3602270713/5000000000) := sin_encl2 _ (4049/1024) (iadd (-7315518861/10000000000) (-3602270713/5000000000) (imul_py (-3630073909/5000000000) (-7259912469/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-55371043/10000000000) (55371043/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-619007521/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-600599017/5000000000) := imul_px (-619007521/5000000000) (-600599017/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-163237159/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-634639269/5000000000) := imul_px (-163237159/1250000000) (-634639269/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-4554877257/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35436315509/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3931481927/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (10352726761/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp434 rp435 h1 h2
  have hx30 : (4179187/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4196109/1048576) := imul_nn (4179187/1048576) (4196109/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8179/2048) (8461/1048576) (by norm_num) hx30
  have hc30 : (-1329014817/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3261699203/5000000000) := cos_encl2 _ (8179/2048) (isub (-1329014817/2000000000) (-3261699203/5000000000) (imul_py (-3292171711/5000000000) (-6584129069/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-60730663/10000000000) (60730663/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3789755517/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7473007373/10000000000) := sin_encl2 _ (8179/2048) (iadd (-3789755517/5000000000) (-7473007373/10000000000) (imul_py (-3763190857/5000000000) (-7526136693/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-1328233/250000000) (1328233/250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-58290733/500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-564680601/5000000000) := imul_px (-58290733/500000000) (-564680601/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-33243817/250000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-646880971/5000000000) := imul_px (-33243817/250000000) (-646880971/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-9401208179/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-36565676711/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3665531391/2000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (970584579/500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp436 rp437 h1 h2
  have hx31 : (4219629/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4236563/1048576) := imul_nn (4219629/1048576) (4236563/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4129/1024) (8467/1048576) (by norm_num) hx31
  have hc31 : (-3175985981/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6226209153/10000000000) := cos_encl2 _ (4129/1024) (isub (-3175985981/5000000000) (-6226209153/10000000000) (imul_py (-251567723/400000000) (-157224701/250000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-62778887/10000000000) (62778887/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7825489541/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7723668621/10000000000) := sin_encl2 _ (4129/1024) (iadd (-7825489541/10000000000) (-7723668621/10000000000) (imul_py (-7774705813/10000000000) (-7774452349/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-3173983/625000000) (3173983/625000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-547925209/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1059839161/10000000000) := imul_px (-547925209/5000000000) (-1059839161/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-168757947/1250000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-32868501/250000000) := imul_px (-168757947/1250000000) (-32868501/250000000) hp31 hs31 (by norm_num)
  have hS31 : (-19350341567/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1175797371/312500000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (16977593379/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (904847577/500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1423891/8388608) := rpow_mid 32 (by norm_num) rp438 rp439 h1 h2
  have hx32 : (1064571/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1068933/262144) := imul_nn (1064571/262144) (1068933/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4167/1024) (2181/262144) (by norm_num) hx32
  have hc32 : (-606299607/1000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1185925227/2000000000) := cos_encl2 _ (4167/1024) (isub (-606299607/1000000000) (-1185925227/2000000000) (imul_py (-5996414871/10000000000) (-2998103667/5000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-66581199/10000000000) (66581199/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-4026288447/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3976260659/5000000000) := sin_encl2 _ (4167/1024) (iadd (-4026288447/5000000000) (-3976260659/5000000000) (imul_py (-8002687593/10000000000) (-8002410619/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-49889301/10000000000) (49889301/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-514569613/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-992965087/10000000000) := imul_px (-514569613/5000000000) (-992965087/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1366852733/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1331715667/10000000000) := imul_px (-1366852733/10000000000) (-1331715667/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-993245559/250000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-38618480959/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (7805370323/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (16765235873/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2803291/16777216) := rpow_mid 33 (by norm_num) rp440 rp441 h1 h2
  have hx33 : (4296097/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4313695/1048576) := imul_nn (4296097/1048576) (4313695/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (1051/256) (8799/1048576) (by norm_num) hx33
  have hc33 : (-5772331709/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1408568973/2500000000) := cos_encl2 _ (1051/256) (isub (-5772331709/10000000000) (-1408568973/2500000000) (imul_py (-5703404203/10000000000) (-2851601699/5000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-34463753/5000000000) (34463753/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8261943711/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8165935643/10000000000) := sin_encl2 _ (1051/256) (iadd (-8261943711/10000000000) (-8165935643/10000000000) (imul_py (-8214084277/10000000000) (-8213795077/10000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-23929717/5000000000) (23929717/5000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-482247041/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-4643271/50000000) := imul_px (-482247041/5000000000) (-4643271/50000000) hp33 hc33 (by norm_num)
  have hi33 : (-138048127/1000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-672964067/5000000000) := imul_px (-138048127/1000000000) (-672964067/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-20347158221/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-39547135159/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (889391211/625000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (15419307739/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2760793/16777216) := rpow_mid 34 (by norm_num) rp442 rp443 h1 h2
  have hx34 : (4332995/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4350525/1048576) := imul_nn (4332995/1048576) (4350525/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (265/64) (8765/1048576) (by norm_num) hx34
  have hc34 : (-2740728751/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2670339779/5000000000) := cos_encl2 _ (265/64) (isub (-2740728751/5000000000) (-2670339779/5000000000) (imul_py (-5411163053/10000000000) (-5410974007/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-70294449/10000000000) (70294449/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4227354663/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2090988047/2500000000) := sin_encl2 _ (265/64) (iadd (-4227354663/5000000000) (-2090988047/2500000000) (imul_py (-1681895531/2000000000) (-8409183859/10000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-45231671/10000000000) (45231671/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-902007193/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-866816753/10000000000) := imul_px (-902007193/10000000000) (-866816753/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-347818469/2500000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-339376937/2500000000) := imul_px (-347818469/2500000000) (-339376937/2500000000) hp34 hs34 (by norm_num)
  have hS34 : (-8319264727/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-5051743989/1250000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (25677971/20000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (14061799991/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2720143/16777216) := rpow_mid 35 (by norm_num) rp444 rp445 h1 h2
  have hx35 : (4368811/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4386389/1048576) := imul_nn (4368811/1048576) (4386389/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4275/1024) (8789/1048576) (by norm_num) hx35
  have hc35 : (-5192620899/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1262112409/2500000000) := cos_encl2 _ (4275/1024) (isub (-5192620899/10000000000) (-1262112409/2500000000) (imul_py (-2560312603/5000000000) (-5120445329/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-71995693/10000000000) (71995693/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-345296083/400000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1709251957/2000000000) := sin_encl2 _ (4275/1024) (iadd (-345296083/400000000) (-1709251957/2000000000) (imul_py (-1717896359/2000000000) (-1717836013/2000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-1073007/250000000) (1073007/250000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-841896021/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-161446119/2000000000) := imul_px (-841896021/10000000000) (-161446119/2000000000) hp35 hc35 (by norm_num)
  have hi35 : (-349899651/2500000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-273303801/2000000000) := imul_px (-349899651/2500000000) (-273303801/2000000000) hp35 hs35 (by norm_num)
  have hS35 : (-5304777457/1250000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-41221182507/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (714961681/625000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (6347640493/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have e1 := imul_nx (4991627569/2500000000) (10360893471/5000000000) hM hS35 (by norm_num)
  have e2 := imul_nn (6702765759/5000000000) (933549471/625000000) hT hI35 (by norm_num)
  have e3 := icmul (-5893272147/2000000000) (-1130122833/400000000) (((35:ℕ)):ℝ) (by positivity) hr35 (by norm_num)
  have hPR : (3905681059/10000000000) ≤ PRe 35 σ t ∧ PRe 35 σ t ≤ (7405507653/10000000000) := iadd (3905681059/10000000000) (7405507653/10000000000) (iadd (16686020897/5000000000) (17829289239/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9986243563/2000000000) (-193224293/40000000) hT hS35 (by norm_num)
  have f2 := imul_py (-6198867669/10000000000) (-5540953027/10000000000) hM hI35 (by norm_num)
  have f3 := icmul (-2449297557/500000000) (-1913126607/400000000) (((35:ℕ)):ℝ) (by positivity) hi35 (by norm_num)
  have hPI : (3437900387/10000000000) ≤ PIm 35 σ t ∧ PIm 35 σ t ≤ (6878745559/10000000000) := isub (3437900387/10000000000) (6878745559/10000000000) (isub (-11097566197/2500000000) (-42107205581/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3905681059/10000000000)^2 ≤ PRe 35 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3437900387/10000000000)^2 ≤ PIm 35 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 35 σ t (131/256) (33/64) (753/640) (2720143/16777216) (3905681059/10000000000) (3437900387/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp35.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨41, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp300 rp301 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt246.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt246.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt246.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt246.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4788927903/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (18831727/39062500) := imul_nn (4788927903/10000000000) (18831727/39062500) hp2 hc2 (by norm_num)
  have hi2 : (2553359821/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1027679601/2000000000) := imul_nn (2553359821/5000000000) (1027679601/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14788927903/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (57894227/39062500) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2553359821/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1027679601/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp302 rp303 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt247.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt247.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt247.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt247.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (153707797/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (314939221/2000000000) := imul_nn (153707797/1000000000) (314939221/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1095947613/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5512105459/10000000000) := imul_nn (1095947613/2000000000) (5512105459/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16326005873/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16395618217/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10586457707/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1331312933/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp304 rp305 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt248.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt248.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt248.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt248.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-329983219/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-295958401/10000000000) := imul_px (-329983219/10000000000) (-295958401/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4908466337/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4937209389/10000000000) := imul_nn (4908466337/10000000000) (4937209389/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (7998011327/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2012457477/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3873731011/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15587712853/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp306 rp307 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt249.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt249.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt249.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt249.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-716622979/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1392191717/10000000000) := imul_px (-716622979/5000000000) (-1392191717/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4151038687/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (20940913/50000000) := imul_nn (4151038687/10000000000) (20940913/50000000) hp5 hs5 (by norm_num)
  have hS5 : (1820347087/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14707468099/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19645962731/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19775895453/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp308 rp309 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt250.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt250.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt250.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt250.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1044754883/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-409212419/2000000000) := imul_px (-1044754883/5000000000) (-409212419/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3417010669/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (216157551/625000000) := imul_nn (3417010669/10000000000) (216157551/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1247326693/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3165351501/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (115314867/50000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23234416269/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp310 rp311 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt251.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt251.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt251.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt251.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-61911259/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1215922863/5000000000) := imul_px (-61911259/250000000) (-1215922863/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2758381293/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (560485587/2000000000) := imul_nn (2758381293/10000000000) (560485587/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (999681657/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5114780139/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25821354693/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6509211051/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp312 rp313 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt252.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt252.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt252.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt252.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1347098579/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-662526411/2500000000) := imul_px (-1347098579/5000000000) (-662526411/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (436524947/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2227649959/10000000000) := imul_nn (436524947/2000000000) (2227649959/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1825654853/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3789727317/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7000994857/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28264494163/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp314 rp315 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt253.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt253.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt253.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt253.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-560015969/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-551710021/2000000000) := imul_px (-560015969/2000000000) (-551710021/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (337437551/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (865281327/5000000000) := imul_nn (337437551/2000000000) (865281327/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4502539567/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4820904529/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29691167183/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29995056817/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp316 rp317 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt254.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt254.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt254.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt254.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-141694851/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-349282419/1250000000) := imul_px (-141694851/500000000) (-349282419/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1259797341/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (651354477/5000000000) := imul_nn (1259797341/10000000000) (651354477/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1668642547/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2026645177/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7737741131/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31297765771/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp318 rp319 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt255.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt255.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt255.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt255.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1409491391/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2782020081/10000000000) := imul_px (-1409491391/5000000000) (-2782020081/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (222931809/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (933075481/10000000000) := imul_nn (222931809/2500000000) (933075481/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-230068047/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-94421863/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (398033647/125000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8057710313/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp320 rp321 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt256.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt256.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt256.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt256.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-346439827/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2737570291/10000000000) := imul_px (-346439827/1250000000) (-2737570291/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (573157627/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (612194021/10000000000) := imul_nn (573157627/10000000000) (612194021/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3921858851/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-698589039/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32415849387/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32843035273/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp322 rp323 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt257.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt257.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt257.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt257.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2701628363/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-667696427/2500000000) := imul_px (-2701628363/10000000000) (-667696427/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (299638679/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (335612199/10000000000) := imul_nn (299638679/10000000000) (335612199/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3311743607/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6163730903/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16357744033/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2073665467/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp324 rp325 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt258.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt258.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt258.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt258.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2617376187/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-647372041/2500000000) := imul_px (-2617376187/10000000000) (-647372041/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (620593/100000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (95741403/10000000000) := imul_nn (620593/100000000) (95741403/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9240863401/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8753219067/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16388773683/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (266195111/80000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp326 rp327 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt259.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt259.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt259.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt259.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1262756243/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2497230463/10000000000) := imul_px (-1262756243/5000000000) (-2497230463/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-36188753/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-110742797/10000000000) := imul_px (-36188753/2500000000) (-110742797/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11766375887/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1125044953/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16316396177/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16581823039/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp328 rp329 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt260.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt260.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt260.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt260.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2428774503/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-299816611/1250000000) := imul_px (-2428774503/10000000000) (-299816611/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (-40713029/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-4541623/156250000) := imul_px (-40713029/1250000000) (-4541623/156250000) hp16 hs16 (by norm_num)
  have hS16 : (-1419515039/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6824491209/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16153544061/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16436491103/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp330 rp331 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt261.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt261.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt261.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt261.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-18630327/80000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2296728597/10000000000) := imul_px (-18630327/80000000) (-2296728597/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-30272763/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-447374889/10000000000) := imul_px (-30272763/625000000) (-447374889/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3304788253/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3189142203/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15911361957/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (32425607317/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp332 rp333 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt262.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt262.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt262.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt262.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2227526979/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-87762303/400000000) := imul_px (-2227526979/10000000000) (-87762303/400000000) hp18 hc18 (by norm_num)
  have hi18 : (-621628593/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-291901641/5000000000) := imul_px (-621628593/10000000000) (-291901641/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4687867061/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1813976859/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (31201095321/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6368360807/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp334 rp335 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt263.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt263.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt263.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt263.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-425266691/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2092025099/10000000000) := imul_px (-425266691/2000000000) (-2092025099/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-185086167/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-140561103/2000000000) := imul_px (-185086167/2500000000) (-140561103/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20877801699/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-20231793689/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (30460750653/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (778474963/250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp336 rp337 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt264.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt264.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt264.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt264.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1013037009/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-497708983/2500000000) := imul_px (-1013037009/5000000000) (-497708983/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-169008843/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-201737087/2500000000) := imul_px (-169008843/2000000000) (-201737087/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-22903875717/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-22222629621/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14807853219/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7583012543/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp338 rp339 h1 h2
  have hx21 : (3756073/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3771351/1048576) := imul_nn (3756073/1048576) (3771351/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7351/2048) (7639/1048576) (by norm_num) hx21
  have hc21 : (-9045720383/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8982399341/10000000000) := cos_encl2 _ (7351/2048) (isub (-9045720383/10000000000) (-8982399341/10000000000) (imul_py (-1802835893/2000000000) (-9013940259/10000000000) pt265.1 hd21.1 (by norm_num)) (imul_nx (-15770459/5000000000) (15770459/5000000000) pt265.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-439516917/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4263715553/10000000000) := sin_encl2 _ (7351/2048) (iadd (-439516917/1000000000) (-4263715553/10000000000) (imul_py (-4329499807/10000000000) (-1082346229/2500000000) pt265.2 hd21.1 (by norm_num)) (imul_nx (-65669363/10000000000) (65669363/10000000000) pt265.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-30117849/156250000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-189141881/1000000000) := imul_px (-30117849/156250000) (-189141881/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-936561633/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-897808201/10000000000) := imul_px (-936561633/10000000000) (-897808201/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-24831418053/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-24114048431/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (5735828961/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (29434241971/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp340 rp341 h1 h2
  have hx22 : (953363/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (957165/262144) := imul_nn (953363/262144) (957165/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7463/2048) (1901/262144) (by norm_num) hx22
  have hc22 : (-4399487187/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4364449441/5000000000) := cos_encl2 _ (7463/2048) (isub (-4399487187/5000000000) (-4364449441/5000000000) (imul_py (-8764051849/10000000000) (-8763821407/10000000000) pt266.1 hd22.1 (by norm_num)) (imul_nx (-1396901/400000000) (1396901/400000000) pt266.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1219824783/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-148501977/312500000) := sin_encl2 _ (7463/2048) (iadd (-1219824783/2500000000) (-148501977/312500000) (imul_py (-4815744511/10000000000) (-963123577/2000000000) pt266.2 hd22.1 (by norm_num)) (imul_nx (-63554621/10000000000) (63554621/10000000000) pt266.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-183119/1000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-224350091/1250000000) := imul_px (-183119/1000000) (-224350091/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-1015450597/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-122137493/1250000000) := imul_px (-1015450597/10000000000) (-122137493/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-26662608053/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25908849159/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (216122611/78125000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (28457142027/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp342 rp343 h1 h2
  have hx23 : (3867961/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3883719/1048576) := imul_nn (3867961/1048576) (3883719/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3785/1024) (7879/1048576) (by norm_num) hx23
  have hc23 : (-4270089447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-423039433/500000000) := cos_encl2 _ (3785/1024) (isub (-4270089447/5000000000) (-423039433/500000000) (imul_py (-2125150941/2500000000) (-850036379/1000000000) pt267.1 hd23.1 (by norm_num)) (imul_nx (-3957513/1000000000) (3957513/1000000000) pt267.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-213229043/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1300707579/2500000000) := sin_encl2 _ (3785/1024) (iadd (-213229043/400000000) (-1300707579/2500000000) (imul_py (-2633426269/5000000000) (-5266703853/10000000000) pt267.2 hd23.1 (by norm_num)) (imul_nx (-63873537/10000000000) (63873537/10000000000) pt267.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1737660457/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-425136927/2500000000) := imul_px (-1737660457/10000000000) (-425136927/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-542318377/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-261431337/2500000000) := imul_px (-542318377/5000000000) (-261431337/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-2840026851/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-27609396867/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (13289528727/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (27411416679/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp344 rp345 h1 h2
  have hx24 : (3920717/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3936435/1048576) := imul_nn (3920717/1048576) (3936435/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7673/2048) (7859/1048576) (by norm_num) hx24
  have hc24 : (-8267709037/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1022777841/1250000000) := cos_encl2 _ (7673/2048) (isub (-8267709037/10000000000) (-1022777841/1250000000) (imul_py (-514067587/625000000) (-8224850373/10000000000) pt268.1 hd24.1 (by norm_num)) (imul_nx (-8525529/2000000000) (8525529/2000000000) pt268.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-229967191/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2812863633/5000000000) := sin_encl2 _ (7673/2048) (iadd (-229967191/400000000) (-2812863633/5000000000) (imul_py (-2843766697/5000000000) (-5687373647/10000000000) pt268.2 hd24.1 (by norm_num)) (imul_nx (-61646381/10000000000) (61646381/10000000000) pt268.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1646254767/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1609129431/10000000000) := imul_px (-1646254767/10000000000) (-1609129431/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-114476871/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-276591203/2500000000) := imul_px (-114476871/1000000000) (-276591203/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (-30046523277/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-14609263149/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (3179286093/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (26305051867/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp346 rp347 h1 h2
  have hx25 : (496397/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (498419/131072) := imul_nn (496397/131072) (498419/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1943/512) (1011/131072) (by norm_num) hx25
  have hc25 : (-499220627/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7893525571/10000000000) := cos_encl2 _ (1943/512) (isub (-499220627/625000000) (-7893525571/10000000000) (imul_py (-794064591/1000000000) (-7940409693/10000000000) pt269.1 hd25.1 (by norm_num)) (imul_nx (-23442061/5000000000) (23442061/5000000000) pt269.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-613958259/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3008452159/5000000000) := sin_encl2 _ (1943/512) (iadd (-613958259/1000000000) (-3008452159/5000000000) (imul_py (-6078333863/10000000000) (-1215630609/2000000000) pt269.2 hd25.1 (by norm_num)) (imul_nx (-61248727/10000000000) (61248727/10000000000) pt269.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-48682341/312500000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-190032817/1250000000) := imul_px (-48682341/312500000) (-190032817/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (-299355873/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1158832531/10000000000) := imul_px (-299355873/2500000000) (-1158832531/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-31604358189/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15369394417/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (6059216313/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3143277417/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp348 rp349 h1 h2
  have hx26 : (2009603/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2017789/524288) := imul_nn (2009603/524288) (2017789/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3933/1024) (4093/524288) (by norm_num) hx26
  have hc26 : (-120369401/156250000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7602915413/10000000000) := cos_encl2 _ (3933/1024) (isub (-120369401/156250000) (-7602915413/10000000000) (imul_py (-153067903/200000000) (-7653161927/10000000000) pt270.1 hd26.1 (by norm_num)) (imul_nx (-25123257/5000000000) (25123257/5000000000) pt270.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6496016119/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-797040409/1250000000) := sin_encl2 _ (3933/1024) (iadd (-6496016119/10000000000) (-797040409/1250000000) (imul_py (-3218133881/5000000000) (-6436071629/10000000000) pt270.2 hd26.1 (by norm_num)) (imul_nx (-59748357/10000000000) (59748357/10000000000) pt270.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-36820977/250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-459263/3200000) := imul_px (-36820977/250000000) (-459263/3200000) hp26 hc26 (by norm_num)
  have hi26 : (-620978157/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-601826979/5000000000) := imul_px (-620978157/5000000000) (-601826979/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-33077197269/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-32173985709/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (11497454469/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (11971282689/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp350 rp351 h1 h2
  have hx27 : (1016411/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1020581/262144) := imul_nn (1016411/262144) (1020581/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7957/2048) (2085/262144) (by norm_num) hx27
  have hc27 : (-7413793907/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7305870823/10000000000) := cos_encl2 _ (7957/2048) (isub (-7413793907/10000000000) (-7305870823/10000000000) (imul_py (-1839987191/2500000000) (-3679857983/5000000000) pt271.1 hd27.1 (by norm_num)) (imul_nx (-53845143/10000000000) (53845143/10000000000) pt271.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3414204737/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3355559259/5000000000) := sin_encl2 _ (7957/2048) (iadd (-3414204737/5000000000) (-3355559259/5000000000) (imul_py (-6769871063/10000000000) (-6769656929/10000000000) pt271.2 hd27.1 (by norm_num)) (imul_nx (-58538411/10000000000) (58538411/10000000000) pt271.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1390517649/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-169093111/1250000000) := imul_px (-1390517649/10000000000) (-169093111/1250000000) hp27 hc27 (by norm_num)
  have hi27 : (-640362007/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-621310689/5000000000) := imul_px (-640362007/5000000000) (-621310689/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17233857459/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-33526730597/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (5428546231/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2837493/1250000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp352 rp353 h1 h2
  have hx28 : (2055355/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2063685/524288) := imul_nn (2055355/524288) (2063685/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8045/2048) (4165/524288) (by norm_num) hx28
  have hc28 : (-1423718901/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7005886707/10000000000) := cos_encl2 _ (8045/2048) (isub (-1423718901/2000000000) (-7005886707/10000000000) (imul_py (-7062352031/10000000000) (-7062129181/10000000000) pt272.1 hd28.1 (by norm_num)) (imul_nx (-28121237/5000000000) (28121237/5000000000) pt272.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1427175389/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7023445383/10000000000) := sin_encl2 _ (8045/2048) (iadd (-1427175389/2000000000) (-7023445383/10000000000) (imul_py (-110621451/156250000) (-884943683/1250000000) pt272.2 hd28.1 (by norm_num)) (imul_nx (-56104081/10000000000) (56104081/10000000000) pt272.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-32767983/250000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-63664137/500000000) := imul_px (-32767983/250000000) (-63664137/500000000) hp28 hc28 (by norm_num)
  have hi28 : (-1313901469/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-79779621/625000000) := imul_px (-1313901469/10000000000) (-79779621/625000000) hp28 hs28 (by norm_num)
  have hS28 : (-17889217119/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34800013337/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4080056691/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1338966879/625000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp354 rp355 h1 h2
  have hx29 : (1038571/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1042709/262144) := imul_nn (1038571/262144) (1042709/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4065/1024) (2069/262144) (by norm_num) hx29
  have hc29 : (-136413177/200000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6704163147/10000000000) := cos_encl2 _ (4065/1024) (isub (-136413177/200000000) (-6704163147/10000000000) (imul_py (-3381258157/5000000000) (-6762305683/10000000000) pt273.1 hd29.1 (by norm_num)) (imul_nx (-7267817/1250000000) (7267817/1250000000) pt273.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7420080969/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7313103729/10000000000) := sin_encl2 _ (4065/1024) (iadd (-7420080969/10000000000) (-7313103729/10000000000) (imul_py (-3683353537/5000000000) (-920809703/1250000000) pt273.2 hd29.1 (by norm_num)) (imul_nx (-10674779/2000000000) (10674779/2000000000) pt273.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-246736119/2000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-119676183/1000000000) := imul_px (-246736119/2000000000) (-119676183/1000000000) hp29 hc29 (by norm_num)
  have hi29 : (-167762567/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-261092793/2000000000) := imul_px (-167762567/1250000000) (-261092793/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-37012114833/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35996775167/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (19058182919/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (20118006099/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp356 rp357 h1 h2
  have hx30 : (1049027/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1053245/262144) := imul_nn (1049027/262144) (1053245/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (2053/512) (2109/262144) (by norm_num) hx30
  have hc30 : (-1630904023/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3200306597/5000000000) := cos_encl2 _ (2053/512) (isub (-1630904023/2500000000) (-3200306597/5000000000) (imul_py (-6462219211/10000000000) (-258480403/400000000) pt274.1 hd30.1 (by norm_num)) (imul_nx (-61396881/10000000000) (61396881/10000000000) pt274.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7683485279/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1515851731/2000000000) := sin_encl2 _ (2053/512) (iadd (-7683485279/10000000000) (-1515851731/2000000000) (imul_py (-1526299091/2000000000) (-7631248479/10000000000) pt274.2 hd30.1 (by norm_num)) (imul_nx (-812341/156250000) (812341/156250000) pt274.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-231962679/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1122924427/10000000000) := imul_px (-231962679/2000000000) (-1122924427/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1366022927/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1329706143/10000000000) := imul_px (-1366022927/10000000000) (-1329706143/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-9542982057/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-18559849797/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (2211519999/1250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4697074989/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp358 rp359 h1 h2
  have hx31 : (4236543/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4253441/1048576) := imul_nn (4236543/1048576) (4253441/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8291/2048) (8449/1048576) (by norm_num) hx31
  have hc31 : (-6226559847/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3049726077/5000000000) := cos_encl2 _ (8291/2048) (isub (-6226559847/10000000000) (-3049726077/5000000000) (imul_py (-1540776509/2500000000) (-1232581193/2000000000) pt275.1 hd31.1 (by norm_num)) (imul_nx (-63453811/10000000000) (63453811/10000000000) pt275.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1981172873/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-782511623/1000000000) := sin_encl2 _ (8291/2048) (iadd (-1981172873/2500000000) (-782511623/1000000000) (imul_py (-7875031683/10000000000) (-7874776039/10000000000) pt275.2 hd31.1 (by norm_num)) (imul_nx (-49659809/10000000000) (49659809/10000000000) pt275.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1088720589/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-210456711/2000000000) := imul_px (-1088720589/10000000000) (-210456711/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1385640707/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1349996839/10000000000) := imul_px (-1385640707/10000000000) (-1349996839/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-39260648817/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38171983149/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (3261303857/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (17438303117/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp360 rp361 h1 h2
  have hx32 : (4275731/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4293101/1048576) := imul_nn (4275731/1048576) (4293101/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (523/128) (8685/1048576) (by norm_num) hx32
  have hc32 : (-5929836451/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2897718757/5000000000) := cos_encl2 _ (523/128) (isub (-5929836451/10000000000) (-2897718757/5000000000) (imul_py (-5862737533/10000000000) (-366408527/625000000) pt276.1 hd32.1 (by norm_num)) (imul_nx (-33549459/5000000000) (33549459/5000000000) pt276.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1629937831/2000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8052293133/10000000000) := sin_encl2 _ (523/128) (iadd (-1629937831/2000000000) (-8052293133/10000000000) (imul_py (-2025282521/2500000000) (-2025213051/2500000000) pt276.2 hd32.1 (by norm_num)) (imul_nx (-48559071/10000000000) (48559071/10000000000) pt276.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-510127963/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-983721831/10000000000) := imul_px (-510127963/5000000000) (-983721831/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1402191903/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-683401083/5000000000) := imul_px (-1402191903/10000000000) (-683401083/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40280904743/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-1957785249/500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (7452163691/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (16071500951/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp362 rp363 h1 h2
  have hx33 : (2156847/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2165457/524288) := imul_nn (2156847/524288) (2165457/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4221/1024) (4305/524288) (by norm_num) hx33
  have hc33 : (-1126894599/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5497855133/10000000000) := cos_encl2 _ (4221/1024) (isub (-1126894599/2000000000) (-5497855133/10000000000) (imul_py (-173945559/312500000) (-34787939/62500000) pt277.1 hd33.1 (by norm_num)) (imul_nx (-68215107/10000000000) (68215107/10000000000) pt277.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4176669363/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8261648063/10000000000) := sin_encl2 _ (4221/1024) (iadd (-4176669363/5000000000) (-8261648063/10000000000) (imul_py (-4153816713/5000000000) (-8307353363/10000000000) pt277.2 hd33.1 (by norm_num)) (imul_nx (-457053/100000000) (457053/100000000) pt277.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-954406381/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-45931519/500000000) := imul_px (-954406381/10000000000) (-45931519/500000000) hp33 hc33 (by norm_num)
  have hi33 : (-282989369/2000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-43138419/312500000) := imul_px (-282989369/2000000000) (-43138419/312500000) hp33 hs33 (by norm_num)
  have hS33 : (-10308827781/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-62616149/15625000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (13489380537/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (14691071543/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp364 rp365 h1 h2
  have hx34 : (2175239/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2183929/524288) := imul_nn (2175239/524288) (2183929/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4257/1024) (4345/524288) (by norm_num) hx34
  have hc34 : (-1335310283/2500000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5200204509/10000000000) := cos_encl2 _ (4257/1024) (isub (-1335310283/2500000000) (-5200204509/10000000000) (imul_py (-5270813323/10000000000) (-2635316159/5000000000) pt278.1 hd34.1 (by norm_num)) (imul_nx (-70427809/10000000000) (70427809/10000000000) pt278.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8541829937/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8454175111/10000000000) := sin_encl2 _ (4257/1024) (iadd (-8541829937/10000000000) (-8454175111/10000000000) (imul_py (-8498148441/10000000000) (-8497856607/10000000000) pt278.2 hd34.1 (by norm_num)) (imul_nx (-5460187/1250000000) (5460187/1250000000) pt278.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-891124483/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-684579/8000000) := imul_px (-891124483/10000000000) (-684579/8000000) hp34 hc34 (by norm_num)
  have hi34 : (-712552907/5000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1391183447/10000000000) := imul_px (-712552907/5000000000) (-1391183447/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42126435607/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-4093005911/1000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (12064274723/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (415621503/312500000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp366 rp367 h1 h2
  have hx35 : (4386253/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4403763/1048576) := imul_nn (4386253/1048576) (4403763/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (1073/256) (8755/1048576) (by norm_num) hx35
  have hc35 : (-5049744353/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1226184189/2500000000) := cos_encl2 _ (1073/256) (isub (-5049744353/10000000000) (-1226184189/2500000000) (imul_py (-4977327301/10000000000) (-311072113/625000000) pt279.1 hd35.1 (by norm_num)) (imul_nx (-18104263/2500000000) (18104263/2500000000) pt279.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1742972481/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8631444503/10000000000) := sin_encl2 _ (1073/256) (iadd (-1742972481/2000000000) (-8631444503/10000000000) (imul_py (-1734660923/2000000000) (-8673002293/10000000000) pt279.2 hd35.1 (by norm_num)) (imul_nx (-4155779/1000000000) (4155779/1000000000) pt279.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-830180889/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-397609497/5000000000) := imul_px (-830180889/10000000000) (-397609497/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1432728413/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-174930097/1250000000) := imul_px (-1432728413/10000000000) (-174930097/1250000000) hp35 hs35 (by norm_num)
  have hS35 : (-2684788531/625000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-5215659763/1250000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (1063154631/1000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (297511183/250000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp368 rp369 h1 h2
  have hx36 : (34539/8192) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (34677/8192) := imul_nn (34539/8192) (34677/8192) hT hL36 (by norm_num)
  have hd36 := dtrig _ (2163/512) (69/8192) (by norm_num) hx36
  have hc36 : (-4761061447/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4612084357/10000000000) := cos_encl2 _ (2163/512) (isub (-4761061447/10000000000) (-4612084357/10000000000) (imul_py (-2343328013/5000000000) (-2343244889/5000000000) pt280.1 hd36.1 (by norm_num)) (imul_nx (-74405421/10000000000) (74405421/10000000000) pt280.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8873231589/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8793968217/10000000000) := sin_encl2 _ (2163/512) (iadd (-8873231589/10000000000) (-8793968217/10000000000) (imul_py (-441687829/500000000) (-4416721613/5000000000) pt280.2 hd36.1 (by norm_num)) (imul_nx (-39475009/10000000000) (39475009/10000000000) pt280.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-771603833/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-737068227/10000000000) := imul_px (-771603833/10000000000) (-737068227/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-44938899/312500000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-281077017/2000000000) := imul_px (-44938899/312500000) (-281077017/2000000000) hp36 hs36 (by norm_num)
  have hS36 : (-43728220329/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42462346331/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (4596750771/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (2099012447/2000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp370 rp371 h1 h2
  have hx37 : (4454639/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4472593/1048576) := imul_nn (4454639/1048576) (4472593/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4359/1024) (8977/1048576) (by norm_num) hx37
  have hc37 : (-17905883/40000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4322548489/10000000000) := cos_encl2 _ (4359/1024) (isub (-17905883/40000000) (-4322548489/10000000000) (imul_py (-879918047/2000000000) (-1099857251/2500000000) pt281.1 hd37.1 (by norm_num)) (imul_nx (-15376103/2000000000) (15376103/2000000000) pt281.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-4508921989/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2235545979/2500000000) := sin_encl2 _ (4359/1024) (iadd (-4508921989/5000000000) (-2235545979/2500000000) (imul_py (-4490089247/5000000000) (-44899247/50000000) pt281.2 hd37.1 (by norm_num)) (imul_nx (-9416371/2500000000) (9416371/2500000000) pt281.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-143091479/2000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-681178959/10000000000) := imul_px (-143091479/2000000000) (-681178959/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-360321977/2500000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1409175061/10000000000) := imul_px (-360321977/2500000000) (-1409175061/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-11110919431/2500000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-4314352529/1000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (3876106817/5000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (4542943587/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1322685/8388608) := rpow_mid 38 (by norm_num) rp372 rp373 h1 h2
  have hx38 : (4487745/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4506047/1048576) := imul_nn (4487745/1048576) (4506047/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8783/2048) (9151/1048576) (by norm_num) hx38
  have hc38 : (-4191956559/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-4032700723/10000000000) := cos_encl2 _ (8783/2048) (isub (-4191956559/10000000000) (-4032700723/10000000000) (imul_py (-128512717/312500000) (-2056125169/5000000000) pt282.1 hd38.1 (by norm_num)) (imul_nx (-15909923/2000000000) (15909923/2000000000) pt282.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9151157193/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2269757879/2500000000) := sin_encl2 _ (8783/2048) (iadd (-9151157193/10000000000) (-2269757879/2500000000) (imul_py (-4557633957/5000000000) (-1822984159/2000000000) pt282.2 hd38.1 (by norm_num)) (imul_nx (-35889279/10000000000) (35889279/10000000000) pt282.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-132194473/2000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-626889041/10000000000) := imul_px (-132194473/2000000000) (-626889041/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-721460483/5000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1411348313/10000000000) := imul_px (-721460483/5000000000) (-1411348313/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-45104650089/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-43770414331/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1577323167/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (7674538861/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2610705/16777216) := rpow_mid 39 (by norm_num) rp374 rp375 h1 h2
  have hx39 : (4519481/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4537799/1048576) := imul_nn (4519481/1048576) (4537799/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8845/2048) (9159/1048576) (by norm_num) hx39
  have hc39 : (-15294079/39062500) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-750759607/2000000000) := cos_encl2 _ (8845/2048) (isub (-15294079/39062500) (-750759607/2000000000) (imul_py (-3834614271/10000000000) (-958616997/2500000000) pt283.1 hd39.1 (by norm_num)) (imul_nx (-80669953/10000000000) (80669953/10000000000) pt283.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-1853812629/2000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9201722393/10000000000) := sin_encl2 _ (8845/2048) (iadd (-1853812629/2000000000) (-9201722393/10000000000) (imul_py (-9235568927/10000000000) (-9235216611/10000000000) pt283.2 hd39.1 (by norm_num)) (imul_nx (-16747109/5000000000) (16747109/5000000000) pt283.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-609257943/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-287914079/5000000000) := imul_px (-609257943/10000000000) (-287914079/5000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1442360253/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1411533281/10000000000) := imul_px (-1442360253/10000000000) (-1411533281/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-714279813/156250000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-44346242489/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (973386483/2000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (313150279/500000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2577355/16777216) := rpow_mid 40 (by norm_num) rp376 rp377 h1 h2
  have hx40 : (4550585/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4569159/1048576) := imul_nn (4550585/1048576) (4569159/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4453/1024) (9287/1048576) (by norm_num) hx40
  have hc40 : (-182032187/500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1737479613/5000000000) := cos_encl2 _ (4453/1024) (isub (-182032187/500000000) (-1737479613/5000000000) (imul_py (-444733907/1250000000) (-355773171/1000000000) pt284.1 hd40.1 (by norm_num)) (imul_nx (-20693121/2500000000) (20693121/2500000000) pt284.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-1875436299/2000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-372551697/400000000) := sin_encl2 _ (4453/1024) (iadd (-1875436299/2000000000) (-372551697/400000000) (imul_py (-1869134047/2000000000) (-1869060737/2000000000) pt284.2 hd40.1 (by norm_num)) (imul_nx (-1575563/500000000) (1575563/500000000) pt284.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-139821043/2500000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-263096511/5000000000) := imul_px (-139821043/2500000000) (-263096511/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1440544463/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-705166919/5000000000) := imul_px (-1440544463/10000000000) (-705166919/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-11568298051/2500000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-44872435511/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (214149247/625000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (2426335871/5000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (2508579/16777216) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2545239/16777216) := rpow_mid 41 (by norm_num) rp446 rp447 h1 h2
  have hx41 : (71585/16384) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (71871/16384) := imul_nn (71585/16384) (71871/16384) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4483/1024) (143/16384) (by norm_num) hx41
  have hc41 : (-3365028619/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1600007899/5000000000) := cos_encl2 _ (4483/1024) (isub (-3365028619/10000000000) (-1600007899/5000000000) (imul_py (-131303389/400000000) (-820614923/2500000000) pt285.1 hd41.1 (by norm_num)) (imul_nx (-41221947/5000000000) (41221947/5000000000) pt285.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2368632471/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2354217279/2500000000) := sin_encl2 _ (4483/1024) (iadd (-2368632471/2500000000) (-2354217279/2500000000) (imul_py (-4722939697/5000000000) (-4722759803/5000000000) pt285.2 hd41.1 (by norm_num)) (imul_nx (-2865049/1000000000) (2865049/1000000000) pt285.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-255250993/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-239237917/5000000000) := imul_px (-255250993/5000000000) (-239237917/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-143736261/1000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-281607629/2000000000) := imul_px (-143736261/1000000000) (-281607629/2000000000) hp41 hs41 (by norm_num)
  have hS41 : (-4678369419/1000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-9070182269/2000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (994512671/5000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (3444633597/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have e1 := imul_nx (69199999/31250000) (4605269897/2000000000) hM hS41 (by norm_num)
  have e2 := imul_nn (585053157/2500000000) (4068973437/10000000000) hT hI41 (by norm_num)
  have e3 := icmul (-10465290713/5000000000) (-9808754597/5000000000) (((41:ℕ)):ℝ) (by positivity) hr41 (by norm_num)
  have hPR : (1776815441/5000000000) ≤ PRe 41 σ t ∧ PRe 41 σ t ≤ (233681679/312500000) := iadd (1776815441/5000000000) (233681679/312500000) (iadd (6121053077/2500000000) (13547661461/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-27631619381/5000000000) (-53358181629/10000000000) hT hS41 (by norm_num)
  have f2 := imul_py (-1695405599/10000000000) (-48560189/500000000) hM hI41 (by norm_num)
  have f3 := icmul (-5893186701/1000000000) (-11545912789/2000000000) (((41:ℕ)):ℝ) (by positivity) hi41 (by norm_num)
  have hPI : (3437528963/10000000000) ≤ PIm 41 σ t ∧ PIm 41 σ t ≤ (363454549/500000000) := isub (3437528963/10000000000) (363454549/500000000) (isub (-27146017491/5000000000) (-5166277603/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1776815441/5000000000)^2 ≤ PRe 41 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3437528963/10000000000)^2 ≤ PIm 41 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 41 σ t (65/128) (131/256) (189/160) (2545239/16777216) (1776815441/5000000000) (3437528963/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp41.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨36, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp378 rp379 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt246.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt246.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt246.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt246.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (596997371/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4807886781/10000000000) := imul_nn (596997371/1250000000) (4807886781/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5092911419/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (640563031/1250000000) := imul_nn (5092911419/10000000000) (640563031/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1846997371/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14807886781/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5092911419/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (640563031/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp380 rp381 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt247.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt247.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt247.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt247.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (765247883/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1567952831/10000000000) := imul_nn (765247883/5000000000) (1567952831/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2728136137/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5488501137/10000000000) := imul_nn (2728136137/5000000000) (5488501137/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8153237367/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4093959903/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10549183693/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2122601077/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp382 rp383 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt248.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt248.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt248.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt248.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-328201093/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-58872013/2000000000) := imul_px (-328201093/10000000000) (-58872013/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4881957949/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1227636303/2500000000) := imul_nn (4881957949/10000000000) (1227636303/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (15978273641/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16081479547/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7715570821/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15523550597/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp384 rp385 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt249.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt249.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt249.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt249.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-142426357/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-691733307/5000000000) := imul_px (-142426357/1000000000) (-691733307/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4125023419/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1040483643/2500000000) := imul_nn (4125023419/10000000000) (1040483643/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (14554010071/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14698012933/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19556165061/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19685485169/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp386 rp387 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt250.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt250.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt250.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt250.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2074936237/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1015895861/5000000000) := imul_px (-2074936237/10000000000) (-1015895861/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3393178539/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (42929987/125000000) := imul_nn (3393178539/10000000000) (42929987/125000000) hp6 hs6 (by norm_num)
  have hS6 : (6239536917/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12666221211/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (57373359/25000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23119884129/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp388 rp389 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt251.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt251.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt251.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt251.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-98307901/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-301678873/1250000000) := imul_px (-98307901/400000000) (-301678873/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (547498783/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1390603323/5000000000) := imul_nn (547498783/2000000000) (1390603323/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (10021376309/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10252790227/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5137367503/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1036043631/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp390 rp391 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt252.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt252.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt252.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt252.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1336200717/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-131433331/500000000) := imul_px (-1336200717/5000000000) (-131433331/500000000) hp8 hc8 (by norm_num)
  have hi8 : (1082483787/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (441925709/2000000000) := imul_nn (1082483787/5000000000) (441925709/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (58791799/80000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7624123607/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27851805089/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (702767983/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp392 rp393 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt253.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt253.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt253.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt253.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2711084/9765625) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2734974921/10000000000) := imul_px (-2711084/9765625) (-2734974921/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (52274021/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1715773051/10000000000) := imul_nn (52274021/312500000) (1715773051/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4572824859/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2444574343/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29524573761/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29826492371/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp394 rp395 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt254.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt254.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt254.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt254.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2808522221/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-110769561/400000000) := imul_px (-2808522221/10000000000) (-110769561/400000000) hp10 hc10 (by norm_num)
  have hi10 : (624258439/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1291044459/10000000000) := imul_nn (624258439/5000000000) (1291044459/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (882151319/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2119909661/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30773090639/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3111753683/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp396 rp397 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt255.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt255.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt255.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt255.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2792701603/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2756083187/10000000000) := imul_px (-2792701603/10000000000) (-2756083187/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (110426703/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (231094121/2500000000) := imul_nn (110426703/1250000000) (231094121/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-205679793/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-318086763/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31656504263/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16020956657/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp398 rp399 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt256.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt256.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt256.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt256.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2744746623/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2711126069/10000000000) := imul_px (-2744746623/10000000000) (-2711126069/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (35476317/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (30314021/500000000) := imul_nn (35476317/625000000) (30314021/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-943286397/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-669459919/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6444825067/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16324096867/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp400 rp401 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt257.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt257.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt257.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt257.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2674694713/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-105766397/400000000) := imul_px (-2674694713/10000000000) (-105766397/400000000) hp13 hc13 (by norm_num)
  have hi13 : (593303/20000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (166133171/5000000000) := imul_nn (593303/20000000) (166133171/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6447840301/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-18723311/31250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6504155367/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8245115019/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp402 rp403 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt258.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt258.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt258.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt258.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2590532653/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-320366401/1250000000) := imul_px (-2590532653/10000000000) (-320366401/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (1535571/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (94759489/10000000000) := imul_nn (1535571/250000000) (94759489/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4519186477/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1069298841/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1303287987/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6615043913/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp404 rp405 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt259.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt259.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt259.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt259.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2498937647/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2470953429/10000000000) := imul_px (-2498937647/10000000000) (-2470953429/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-7161591/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-10957751/1000000000) := imul_px (-7161591/500000000) (-10957751/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11537310601/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11025344157/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (6487793571/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6593128411/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp406 rp407 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt260.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt260.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt260.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt260.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2402611703/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-474539251/2000000000) := imul_px (-2402611703/10000000000) (-474539251/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-322195741/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-57506577/2000000000) := imul_px (-322195741/10000000000) (-57506577/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-108905643/78125000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3349510103/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16058386057/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3267810917/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp408 rp409 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt261.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt261.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt261.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt261.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-460631907/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-454290007/2000000000) := imul_px (-460631907/2000000000) (-454290007/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-479033157/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-110612733/2500000000) := imul_px (-479033157/10000000000) (-110612733/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-16243081839/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15669490447/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31637738957/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16117829119/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp410 rp411 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt262.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt262.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt262.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt262.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-550629649/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-271178093/1250000000) := imul_px (-550629649/2500000000) (-271178093/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (-307324793/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-144312221/2500000000) := imul_px (-307324793/5000000000) (-144312221/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-3689120087/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-17838915191/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (31023089371/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15829204677/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp412 rp413 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt263.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt263.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt263.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt263.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-420403423/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2068101121/10000000000) := imul_px (-420403423/2000000000) (-2068101121/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-731878229/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-173692093/2500000000) := imul_px (-731878229/10000000000) (-173692093/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-410952351/200000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2488377039/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (15145605571/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (15481820491/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp414 rp415 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt264.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt264.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt264.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt264.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1001251437/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1967674707/10000000000) := imul_px (-1001251437/5000000000) (-1967674707/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-167042611/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-6380483/80000000) := imul_px (-167042611/2000000000) (-6380483/80000000) hp20 hs20 (by norm_num)
  have hS20 : (-2818765053/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21874691019/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (29455998087/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (30166080607/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp416 rp417 h1 h2
  have hx21 : (3756073/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3771351/1048576) := imul_nn (3756073/1048576) (3771351/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7351/2048) (7639/1048576) (by norm_num) hx21
  have hc21 : (-9045720383/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8982399341/10000000000) := cos_encl2 _ (7351/2048) (isub (-9045720383/10000000000) (-8982399341/10000000000) (imul_py (-1802835893/2000000000) (-9013940259/10000000000) pt265.1 hd21.1 (by norm_num)) (imul_nx (-15770459/5000000000) (15770459/5000000000) pt265.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-439516917/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4263715553/10000000000) := sin_encl2 _ (7351/2048) (iadd (-439516917/1000000000) (-4263715553/10000000000) (imul_py (-4329499807/10000000000) (-1082346229/2500000000) pt265.2 hd21.1 (by norm_num)) (imul_nx (-65669363/10000000000) (65669363/10000000000) pt265.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-238094373/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-934528799/5000000000) := imul_px (-238094373/1250000000) (-934528799/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-925489627/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-177438781/2000000000) := imul_px (-925489627/10000000000) (-177438781/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1528429713/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23743748617/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1426525423/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (14639443351/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp418 rp419 h1 h2
  have hx22 : (953363/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (957165/262144) := imul_nn (953363/262144) (957165/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7463/2048) (1901/262144) (by norm_num) hx22
  have hc22 : (-4399487187/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4364449441/5000000000) := cos_encl2 _ (7463/2048) (isub (-4399487187/5000000000) (-4364449441/5000000000) (imul_py (-8764051849/10000000000) (-8763821407/10000000000) pt266.1 hd22.1 (by norm_num)) (imul_nx (-1396901/400000000) (1396901/400000000) pt266.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1219824783/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-148501977/312500000) := sin_encl2 _ (7463/2048) (iadd (-1219824783/2500000000) (-148501977/312500000) (imul_py (-4815744511/10000000000) (-963123577/2000000000) pt266.2 hd22.1 (by norm_num)) (imul_nx (-63554621/10000000000) (63554621/10000000000) pt266.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-180921199/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-70930399/400000000) := imul_px (-180921199/1000000000) (-70930399/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-1003263121/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-120671629/1250000000) := imul_px (-1003263121/10000000000) (-120671629/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-13132043699/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-1594813037/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (27527245339/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (2831351367/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp420 rp421 h1 h2
  have hx23 : (3867961/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3883719/1048576) := imul_nn (3867961/1048576) (3883719/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3785/1024) (7879/1048576) (by norm_num) hx23
  have hc23 : (-4270089447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-423039433/500000000) := cos_encl2 _ (3785/1024) (isub (-4270089447/5000000000) (-423039433/500000000) (imul_py (-2125150941/2500000000) (-850036379/1000000000) pt267.1 hd23.1 (by norm_num)) (imul_nx (-3957513/1000000000) (3957513/1000000000) pt267.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-213229043/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1300707579/2500000000) := sin_encl2 _ (3785/1024) (iadd (-213229043/400000000) (-1300707579/2500000000) (imul_py (-2633426269/5000000000) (-5266703853/10000000000) pt267.2 hd23.1 (by norm_num)) (imul_nx (-63873537/10000000000) (63873537/10000000000) pt267.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1716507027/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1679846603/10000000000) := imul_px (-1716507027/10000000000) (-1679846603/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-214286583/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-516497763/5000000000) := imul_px (-214286583/2000000000) (-516497763/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1119223777/400000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-5439371039/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (3306976553/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (26641131/9765625) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp422 rp423 h1 h2
  have hx24 : (3920717/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3936435/1048576) := imul_nn (3920717/1048576) (3936435/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7673/2048) (7859/1048576) (by norm_num) hx24
  have hc24 : (-8267709037/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1022777841/1250000000) := cos_encl2 _ (7673/2048) (isub (-8267709037/10000000000) (-1022777841/1250000000) (imul_py (-514067587/625000000) (-8224850373/10000000000) pt268.1 hd24.1 (by norm_num)) (imul_nx (-8525529/2000000000) (8525529/2000000000) pt268.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-229967191/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2812863633/5000000000) := sin_encl2 _ (7673/2048) (iadd (-229967191/400000000) (-2812863633/5000000000) (imul_py (-2843766697/5000000000) (-5687373647/10000000000) pt268.2 hd24.1 (by norm_num)) (imul_nx (-61646381/10000000000) (61646381/10000000000) pt268.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-65037751/400000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1589276689/10000000000) := imul_px (-65037751/400000000) (-1589276689/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1130644901/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1092714963/10000000000) := imul_px (-1130644901/10000000000) (-1092714963/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-148032691/50000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-7196532971/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (25325167523/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (26187803181/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp424 rp425 h1 h2
  have hx25 : (496397/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (498419/131072) := imul_nn (496397/131072) (498419/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1943/512) (1011/131072) (by norm_num) hx25
  have hc25 : (-499220627/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7893525571/10000000000) := cos_encl2 _ (1943/512) (isub (-499220627/625000000) (-7893525571/10000000000) (imul_py (-794064591/1000000000) (-7940409693/10000000000) pt269.1 hd25.1 (by norm_num)) (imul_nx (-23442061/5000000000) (23442061/5000000000) pt269.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-613958259/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3008452159/5000000000) := sin_encl2 _ (1943/512) (iadd (-613958259/1000000000) (-3008452159/5000000000) (imul_py (-6078333863/10000000000) (-1215630609/2000000000) pt269.2 hd25.1 (by norm_num)) (imul_nx (-61248727/10000000000) (61248727/10000000000) pt269.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1538369813/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1501266941/10000000000) := imul_px (-1538369813/10000000000) (-1501266941/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1182461723/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-143044123/1250000000) := imul_px (-1182461723/10000000000) (-143044123/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (-31144908013/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1211495953/400000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (120713529/50000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (25043450197/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp426 rp427 h1 h2
  have hx26 : (2009603/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2017789/524288) := imul_nn (2009603/524288) (2017789/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3933/1024) (4093/524288) (by norm_num) hx26
  have hc26 : (-120369401/156250000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7602915413/10000000000) := cos_encl2 _ (3933/1024) (isub (-120369401/156250000) (-7602915413/10000000000) (imul_py (-153067903/200000000) (-7653161927/10000000000) pt270.1 hd26.1 (by norm_num)) (imul_nx (-25123257/5000000000) (25123257/5000000000) pt270.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6496016119/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-797040409/1250000000) := sin_encl2 _ (3933/1024) (iadd (-6496016119/10000000000) (-797040409/1250000000) (imul_py (-3218133881/5000000000) (-6436071629/10000000000) pt270.2 hd26.1 (by norm_num)) (imul_nx (-59748357/10000000000) (59748357/10000000000) pt270.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-727106597/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1417046547/10000000000) := imul_px (-727106597/5000000000) (-1417046547/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-306562557/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-74276991/625000000) := imul_px (-306562557/2500000000) (-74276991/625000000) hp26 hs26 (by norm_num)
  have hS26 : (-32599121207/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-7926111343/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5729113893/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (23855018341/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp428 rp429 h1 h2
  have hx27 : (1016411/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1020581/262144) := imul_nn (1016411/262144) (1020581/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7957/2048) (2085/262144) (by norm_num) hx27
  have hc27 : (-7413793907/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7305870823/10000000000) := cos_encl2 _ (7957/2048) (isub (-7413793907/10000000000) (-7305870823/10000000000) (imul_py (-1839987191/2500000000) (-3679857983/5000000000) pt271.1 hd27.1 (by norm_num)) (imul_nx (-53845143/10000000000) (53845143/10000000000) pt271.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3414204737/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3355559259/5000000000) := sin_encl2 _ (7957/2048) (iadd (-3414204737/5000000000) (-3355559259/5000000000) (imul_py (-6769871063/10000000000) (-6769656929/10000000000) pt271.2 hd27.1 (by norm_num)) (imul_nx (-58538411/10000000000) (58538411/10000000000) pt271.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1372729987/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-667720431/5000000000) := imul_px (-1372729987/10000000000) (-667720431/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-252868169/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-306681507/2500000000) := imul_px (-252868169/2000000000) (-306681507/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-16985925597/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16519943117/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (21652114727/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (22628292313/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp430 rp431 h1 h2
  have hx28 : (2055355/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2063685/524288) := imul_nn (2055355/524288) (2063685/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8045/2048) (4165/524288) (by norm_num) hx28
  have hc28 : (-1423718901/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7005886707/10000000000) := cos_encl2 _ (8045/2048) (isub (-1423718901/2000000000) (-7005886707/10000000000) (imul_py (-7062352031/10000000000) (-7062129181/10000000000) pt272.1 hd28.1 (by norm_num)) (imul_nx (-28121237/5000000000) (28121237/5000000000) pt272.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1427175389/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7023445383/10000000000) := sin_encl2 _ (8045/2048) (iadd (-1427175389/2000000000) (-7023445383/10000000000) (imul_py (-110621451/156250000) (-884943683/1250000000) pt272.2 hd28.1 (by norm_num)) (imul_nx (-56104081/10000000000) (56104081/10000000000) pt272.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1293768907/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-78551037/625000000) := imul_px (-1293768907/10000000000) (-78551037/625000000) hp28 hc28 (by norm_num)
  have hi28 : (-81056869/625000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-31499163/250000000) := imul_px (-81056869/625000000) (-31499163/250000000) hp28 hs28 (by norm_num)
  have hS28 : (-35265620101/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17148351413/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (20355204823/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (21368325793/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp432 rp433 h1 h2
  have hx29 : (1038571/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1042709/262144) := imul_nn (1038571/262144) (1042709/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4065/1024) (2069/262144) (by norm_num) hx29
  have hc29 : (-136413177/200000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6704163147/10000000000) := cos_encl2 _ (4065/1024) (isub (-136413177/200000000) (-6704163147/10000000000) (imul_py (-3381258157/5000000000) (-6762305683/10000000000) pt273.1 hd29.1 (by norm_num)) (imul_nx (-7267817/1250000000) (7267817/1250000000) pt273.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7420080969/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7313103729/10000000000) := sin_encl2 _ (4065/1024) (iadd (-7420080969/10000000000) (-7313103729/10000000000) (imul_py (-3683353537/5000000000) (-920809703/1250000000) pt273.2 hd29.1 (by norm_num)) (imul_nx (-10674779/2000000000) (10674779/2000000000) pt273.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1217559541/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1181123113/10000000000) := imul_px (-1217559541/10000000000) (-1181123113/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1324562711/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-64420239/500000000) := imul_px (-1324562711/10000000000) (-64420239/500000000) hp29 hs29 (by norm_num)
  have hS29 : (-18241589821/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35477825939/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (297353783/156250000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (20079921013/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp434 rp435 h1 h2
  have hx30 : (1049027/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1053245/262144) := imul_nn (1049027/262144) (1053245/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (2053/512) (2109/262144) (by norm_num) hx30
  have hc30 : (-1630904023/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3200306597/5000000000) := cos_encl2 _ (2053/512) (isub (-1630904023/2500000000) (-3200306597/5000000000) (imul_py (-6462219211/10000000000) (-258480403/400000000) pt274.1 hd30.1 (by norm_num)) (imul_nx (-61396881/10000000000) (61396881/10000000000) pt274.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7683485279/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1515851731/2000000000) := sin_encl2 _ (2053/512) (iadd (-7683485279/10000000000) (-1515851731/2000000000) (imul_py (-1526299091/2000000000) (-7631248479/10000000000) pt274.2 hd30.1 (by norm_num)) (imul_nx (-812341/156250000) (812341/156250000) pt274.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1144506017/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1108104053/10000000000) := imul_px (-1144506017/10000000000) (-1108104053/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1347993967/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-65607833/500000000) := imul_px (-1347993967/10000000000) (-65607833/500000000) hp30 hs30 (by norm_num)
  have hS30 : (-37627685659/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-4573241249/1250000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3536529629/2000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (18767764353/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp436 rp437 h1 h2
  have hx31 : (4236543/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4253441/1048576) := imul_nn (4236543/1048576) (4253441/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8291/2048) (8449/1048576) (by norm_num) hx31
  have hc31 : (-6226559847/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3049726077/5000000000) := cos_encl2 _ (8291/2048) (isub (-6226559847/10000000000) (-3049726077/5000000000) (imul_py (-1540776509/2500000000) (-1232581193/2000000000) pt275.1 hd31.1 (by norm_num)) (imul_nx (-63453811/10000000000) (63453811/10000000000) pt275.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1981172873/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-782511623/1000000000) := sin_encl2 _ (8291/2048) (iadd (-1981172873/2500000000) (-782511623/1000000000) (imul_py (-7875031683/10000000000) (-7874776039/10000000000) pt275.2 hd31.1 (by norm_num)) (imul_nx (-49659809/10000000000) (49659809/10000000000) pt275.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1074214157/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1038262303/10000000000) := imul_px (-1074214157/10000000000) (-1038262303/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-54687121/400000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-666004339/5000000000) := imul_px (-54687121/400000000) (-666004339/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-4837737477/1250000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-7524838459/2000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (407886753/250000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (697430227/400000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1423891/8388608) := rpow_mid 32 (by norm_num) rp438 rp439 h1 h2
  have hx32 : (4275731/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4293101/1048576) := imul_nn (4275731/1048576) (4293101/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (523/128) (8685/1048576) (by norm_num) hx32
  have hc32 : (-5929836451/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2897718757/5000000000) := cos_encl2 _ (523/128) (isub (-5929836451/10000000000) (-2897718757/5000000000) (imul_py (-5862737533/10000000000) (-366408527/625000000) pt276.1 hd32.1 (by norm_num)) (imul_nx (-33549459/5000000000) (33549459/5000000000) pt276.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1629937831/2000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8052293133/10000000000) := sin_encl2 _ (523/128) (iadd (-1629937831/2000000000) (-8052293133/10000000000) (imul_py (-2025282521/2500000000) (-2025213051/2500000000) pt276.2 hd32.1 (by norm_num)) (imul_nx (-48559071/10000000000) (48559071/10000000000) pt276.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-503268287/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-970494089/10000000000) := imul_px (-503268287/5000000000) (-970494089/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1383336669/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-269684657/2000000000) := imul_px (-1383336669/10000000000) (-269684657/2000000000) hp32 hs32 (by norm_num)
  have hS32 : (-3970843639/1000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-2412167899/625000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (14932133451/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1608733239/1000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2803291/16777216) := rpow_mid 33 (by norm_num) rp440 rp441 h1 h2
  have hx33 : (2156847/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2165457/524288) := imul_nn (2156847/524288) (2165457/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4221/1024) (4305/524288) (by norm_num) hx33
  have hc33 : (-1126894599/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5497855133/10000000000) := cos_encl2 _ (4221/1024) (isub (-1126894599/2000000000) (-5497855133/10000000000) (imul_py (-173945559/312500000) (-34787939/62500000) pt277.1 hd33.1 (by norm_num)) (imul_nx (-68215107/10000000000) (68215107/10000000000) pt277.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4176669363/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8261648063/10000000000) := sin_encl2 _ (4221/1024) (iadd (-4176669363/5000000000) (-8261648063/10000000000) (imul_py (-4153816713/5000000000) (-8307353363/10000000000) pt277.2 hd33.1 (by norm_num)) (imul_nx (-457053/100000000) (457053/100000000) pt277.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-117682423/1250000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-45308451/500000000) := imul_px (-117682423/1250000000) (-45308451/500000000) hp33 hc33 (by norm_num)
  have hi33 : (-1395752387/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1361703673/10000000000) := imul_px (-1395752387/10000000000) (-1361703673/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-20324947887/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-9875213851/2500000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (1692047633/1250000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (14725628717/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2760793/16777216) := rpow_mid 34 (by norm_num) rp442 rp443 h1 h2
  have hx34 : (2175239/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2183929/524288) := imul_nn (2175239/524288) (2183929/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4257/1024) (4345/524288) (by norm_num) hx34
  have hc34 : (-1335310283/2500000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5200204509/10000000000) := cos_encl2 _ (4257/1024) (isub (-1335310283/2500000000) (-5200204509/10000000000) (imul_py (-5270813323/10000000000) (-2635316159/5000000000) pt278.1 hd34.1 (by norm_num)) (imul_nx (-70427809/10000000000) (70427809/10000000000) pt278.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8541829937/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8454175111/10000000000) := sin_encl2 _ (4257/1024) (iadd (-8541829937/10000000000) (-8454175111/10000000000) (imul_py (-8498148441/10000000000) (-8497856607/10000000000) pt278.2 hd34.1 (by norm_num)) (imul_nx (-5460187/1250000000) (5460187/1250000000) pt278.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-109866717/1250000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-844017009/10000000000) := imul_px (-109866717/1250000000) (-844017009/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1405610103/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-686075671/5000000000) := imul_px (-1405610103/10000000000) (-686075671/5000000000) hp34 hs34 (by norm_num)
  have hS34 : (-4152882951/1000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-40344872413/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (12130770961/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (106827819/80000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2720143/16777216) := rpow_mid 35 (by norm_num) rp444 rp445 h1 h2
  have hx35 : (4386253/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4403763/1048576) := imul_nn (4386253/1048576) (4403763/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (1073/256) (8755/1048576) (by norm_num) hx35
  have hc35 : (-5049744353/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1226184189/2500000000) := cos_encl2 _ (1073/256) (isub (-5049744353/10000000000) (-1226184189/2500000000) (imul_py (-4977327301/10000000000) (-311072113/625000000) pt279.1 hd35.1 (by norm_num)) (imul_nx (-18104263/2500000000) (18104263/2500000000) pt279.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1742972481/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8631444503/10000000000) := sin_encl2 _ (1073/256) (iadd (-1742972481/2000000000) (-8631444503/10000000000) (imul_py (-1734660923/2000000000) (-8673002293/10000000000) pt279.2 hd35.1 (by norm_num)) (imul_nx (-4155779/1000000000) (4155779/1000000000) pt279.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-204682749/2500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-6274011/80000000) := imul_px (-204682749/2500000000) (-6274011/80000000) hp35 hc35 (by norm_num)
  have hi35 : (-1412968157/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1380139763/10000000000) := imul_px (-1412968157/10000000000) (-1380139763/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-21173780253/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10282280947/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (2679450701/2500000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (2993334403/2500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (82623/524288) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (670303/4194304) := rpow_mid 36 (by norm_num) rp448 rp449 h1 h2
  have hx36 : (34539/8192) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (34677/8192) := imul_nn (34539/8192) (34677/8192) hT hL36 (by norm_num)
  have hd36 := dtrig _ (2163/512) (69/8192) (by norm_num) hx36
  have hc36 : (-4761061447/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4612084357/10000000000) := cos_encl2 _ (2163/512) (isub (-4761061447/10000000000) (-4612084357/10000000000) (imul_py (-2343328013/5000000000) (-2343244889/5000000000) pt280.1 hd36.1 (by norm_num)) (imul_nx (-74405421/10000000000) (74405421/10000000000) pt280.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8873231589/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8793968217/10000000000) := sin_encl2 _ (2163/512) (iadd (-8873231589/10000000000) (-8793968217/10000000000) (imul_py (-441687829/500000000) (-4416721613/5000000000) pt280.2 hd36.1 (by norm_num)) (imul_nx (-39475009/10000000000) (39475009/10000000000) pt280.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-47554877/625000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-22713199/312500000) := imul_px (-47554877/625000000) (-22713199/312500000) hp36 hc36 (by norm_num)
  have hi36 : (-1418054999/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1385849067/10000000000) := imul_px (-1418054999/10000000000) (-1385849067/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-21554219269/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-10463986539/2500000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (1859949561/2000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (2117497709/2000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have e1 := imul_nx (20273973919/10000000000) (4209808451/2000000000) hM hS36 (by norm_num)
  have e2 := imul_nn (5470867263/5000000000) (3126617711/2500000000) hT hI36 (by norm_num)
  have e3 := icmul (-427993893/156250000) (-204418791/78125000) (((36:ℕ)):ℝ) (by positivity) hr36 (by norm_num)
  have hPR : (3824099293/10000000000) ≤ PRe 36 σ t ∧ PRe 36 σ t ≤ (7389907851/10000000000) := iadd (3824099293/10000000000) (7389907851/10000000000) (iadd (6243141689/2000000000) (33555513099/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3182615189/625000000) (-49246136649/10000000000) hT hS36 (by norm_num)
  have f2 := imul_py (-2584836071/5000000000) (-4504565343/10000000000) hM hI36 (by norm_num)
  have f3 := icmul (-12762494991/2500000000) (-12472641603/2500000000) (((36:ℕ)):ℝ) (by positivity) hi36 (by norm_num)
  have hPI : (3473288731/10000000000) ≤ PIm 36 σ t ∧ PIm 36 σ t ≤ (6973515457/10000000000) := isub (3473288731/10000000000) (6973515457/10000000000) (isub (-46417277681/10000000000) (-44076464507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3824099293/10000000000)^2 ≤ PRe 36 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3473288731/10000000000)^2 ≤ PIm 36 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 36 σ t (131/256) (33/64) (189/160) (670303/4194304) (3824099293/10000000000) (3473288731/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp36.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (75/64) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (753/640) with g2 | g2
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
    rcases le_total t (753/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (75/64) ≤ |s.im| → |s.im| ≤ (189/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c74
end EM

#print axioms EM.RB_T120_c74.zeta_ne_zero_rect
