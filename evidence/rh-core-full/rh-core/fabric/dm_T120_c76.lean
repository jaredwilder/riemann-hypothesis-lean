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

namespace RB_T120_c76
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

theorem pt0 : ((1373242671/2000000000) ≤ Real.cos (1667/2048) ∧ Real.cos (1667/2048) ≤ (1716553339/2500000000)) ∧ ((3635076139/5000000000) ≤ Real.sin (1667/2048) ∧ Real.sin (1667/2048) ≤ (7270152279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1385416711/5000000000) ≤ Real.cos (1321/1024) ∧ Real.cos (1321/1024) ≤ (2770833423/10000000000)) ∧ ((1921691777/2000000000) ≤ Real.sin (1321/1024) ∧ Real.sin (1321/1024) ≤ (4804229443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-35688927/625000000) ≤ Real.cos (1667/1024) ∧ Real.cos (1667/1024) ≤ (-571022831/10000000000)) ∧ ((4991841667/5000000000) ≤ Real.sin (1667/1024) ∧ Real.sin (1667/1024) ≤ (1996736667/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-626953473/2000000000) ≤ Real.cos (1935/1024) ∧ Real.cos (1935/1024) ≤ (-783691841/2500000000)) ∧ ((4747979401/5000000000) ≤ Real.sin (1935/1024) ∧ Real.sin (1935/1024) ≤ (9495958803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-5082982581/10000000000) ≤ Real.cos (4309/2048) ∧ Real.cos (4309/2048) ≤ (-254149129/500000000)) ∧ ((2152952741/2500000000) ≤ Real.sin (4309/2048) ∧ Real.sin (4309/2048) ≤ (1722362193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-51182341/78125000) ≤ Real.cos (585/256) ∧ Real.cos (585/256) ≤ (-6551339647/10000000000)) ∧ ((7555127319/10000000000) ≤ Real.sin (585/256) ∧ Real.sin (585/256) ≤ (188878183/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3825183137/5000000000) ≤ Real.cos (5001/2048) ∧ Real.cos (5001/2048) ≤ (-7650366273/10000000000)) ∧ ((6439867691/10000000000) ≤ Real.sin (5001/2048) ∧ Real.sin (5001/2048) ≤ (1609966923/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-846449643/1000000000) ≤ Real.cos (1321/512) ∧ Real.cos (1321/512) ≤ (-8464496429/10000000000)) ∧ ((5324687803/10000000000) ≤ Real.sin (1321/512) ∧ Real.sin (1321/512) ≤ (1331171951/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-9056104807/10000000000) ≤ Real.cos (5537/2048) ∧ Real.cos (5537/2048) ≤ (-4528052403/5000000000)) ∧ ((848220861/2000000000) ≤ Real.sin (5537/2048) ∧ Real.sin (5537/2048) ≤ (2120552153/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2368196851/2500000000) ≤ Real.cos (2883/1024) ∧ Real.cos (2883/1024) ≤ (-9472787403/10000000000)) ∧ ((3204106553/10000000000) ≤ Real.sin (2883/1024) ∧ Real.sin (2883/1024) ≤ (1602053277/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9751001999/10000000000) ≤ Real.cos (747/256) ∧ Real.cos (747/256) ≤ (-4875500999/5000000000)) ∧ ((1108823703/5000000000) ≤ Real.sin (747/256) ∧ Real.sin (747/256) ≤ (2217647407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9915782323/10000000000) ≤ Real.cos (771/256) ∧ Real.cos (771/256) ≤ (-4957891161/5000000000)) ∧ ((1295091091/10000000000) ≤ Real.sin (771/256) ∧ Real.sin (771/256) ≤ (323772773/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-124884671/125000000) ≤ Real.cos (3173/1024) ∧ Real.cos (3173/1024) ≤ (-9990773679/10000000000)) ∧ ((214733141/5000000000) ≤ Real.sin (3173/1024) ∧ Real.sin (3173/1024) ≤ (429466283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9992744791/10000000000) ≤ Real.cos (407/128) ∧ Real.cos (407/128) ≤ (-999274479/1000000000)) ∧ ((-380856331/10000000000) ≤ Real.sin (407/128) ∧ Real.sin (407/128) ≤ (-38085633/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4967393293/5000000000) ≤ Real.cos (1667/512) ∧ Real.cos (1667/512) ≤ (-1986957317/2000000000)) ∧ ((-45607289/400000000) ≤ Real.sin (1667/512) ∧ Real.sin (1667/512) ≤ (-71261389/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2457309579/2500000000) ≤ Real.cos (6813/2048) ∧ Real.cos (6813/2048) ≤ (-1965847663/2000000000)) ∧ ((-46003221/250000000) ≤ Real.sin (6813/2048) ∧ Real.sin (6813/2048) ≤ (-1840128839/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-15129739/15625000) ≤ Real.cos (6951/2048) ∧ Real.cos (6951/2048) ≤ (-9683032959/10000000000)) ∧ ((-49955471/200000000) ≤ Real.sin (6951/2048) ∧ Real.sin (6951/2048) ≤ (-2497773549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4752544043/5000000000) ≤ Real.cos (7081/2048) ∧ Real.cos (7081/2048) ≤ (-1901017617/2000000000)) ∧ ((-31069761/100000000) ≤ Real.sin (7081/2048) ∧ Real.sin (7081/2048) ≤ (-3106976099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9301462191/10000000000) ≤ Real.cos (1801/512) ∧ Real.cos (1801/512) ≤ (-930146219/1000000000)) ∧ ((-1835946699/5000000000) ≤ Real.sin (1801/512) ∧ Real.sin (1801/512) ≤ (-3671893397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1815326101/2000000000) ≤ Real.cos (7321/2048) ∧ Real.cos (7321/2048) ≤ (-1134578813/1250000000)) ∧ ((-1049249097/2500000000) ≤ Real.sin (7321/2048) ∧ Real.sin (7321/2048) ≤ (-4196996387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-1766730439/2000000000) ≤ Real.cos (7433/2048) ∧ Real.cos (7433/2048) ≤ (-4416826097/5000000000)) ∧ ((-1171713193/2500000000) ≤ Real.sin (7433/2048) ∧ Real.sin (7433/2048) ≤ (-4686852771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4288420083/5000000000) ≤ Real.cos (1885/512) ∧ Real.cos (1885/512) ≤ (-1715368033/2000000000)) ∧ ((-2570885683/5000000000) ≤ Real.sin (1885/512) ∧ Real.sin (1885/512) ≤ (-1028354273/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-166150189/200000000) ≤ Real.cos (7643/2048) ∧ Real.cos (7643/2048) ≤ (-8307509449/10000000000)) ∧ ((-5566442917/10000000000) ≤ Real.sin (7643/2048) ∧ Real.sin (7643/2048) ≤ (-1391610729/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-8031738763/10000000000) ≤ Real.cos (7741/2048) ∧ Real.cos (7741/2048) ≤ (-4015869381/5000000000)) ∧ ((-5957446807/10000000000) ≤ Real.sin (7741/2048) ∧ Real.sin (7741/2048) ≤ (-2978723403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (133/256) 133 256 (3150983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 132 256 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-7749938647/10000000000) ≤ Real.cos (7835/2048) ∧ Real.cos (7835/2048) ≤ (-3874969323/5000000000)) ∧ ((-631968757/1000000000) ≤ Real.sin (7835/2048) ∧ Real.sin (7835/2048) ≤ (-6319687569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (133/256) 133 256 (3087427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 132 256 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-466348459/625000000) ≤ Real.cos (3963/1024) ∧ Real.cos (3963/1024) ≤ (-7461575343/10000000000)) ∧ ((-66576943/100000000) ≤ Real.sin (3963/1024) ∧ Real.sin (3963/1024) ≤ (-6657694299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (133/256) 133 256 (378435/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1533357/8388608) :=
  rpow_hi 27 (by norm_num) (33/64) 132 256 (1533357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1434421379/2000000000) ≤ Real.cos (8013/2048) ∧ Real.cos (8013/2048) ≤ (-3586053447/5000000000)) ∧ ((-6968563891/10000000000) ≤ Real.sin (8013/2048) ∧ Real.sin (8013/2048) ≤ (-696856389/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (133/256) 133 256 (46419/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3009743/16777216) :=
  rpow_hi 28 (by norm_num) (33/64) 132 256 (3009743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-6876790943/10000000000) ≤ Real.cos (4049/1024) ∧ Real.cos (4049/1024) ≤ (-3438395471/5000000000)) ∧ ((-3630073909/5000000000) ≤ Real.sin (4049/1024) ∧ Real.sin (4049/1024) ≤ (-7260147817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (133/256) 133 256 (2917145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1477887/8388608) :=
  rpow_hi 29 (by norm_num) (33/64) 132 256 (1477887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-3292171711/5000000000) ≤ Real.cos (8179/2048) ∧ Real.cos (8179/2048) ≤ (-6584343421/10000000000)) ∧ ((-3763190857/5000000000) ≤ Real.sin (8179/2048) ∧ Real.sin (8179/2048) ≤ (-7526381713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (133/256) 133 256 (358277/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2904555/16777216) :=
  rpow_hi 30 (by norm_num) (33/64) 132 256 (2904555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 134 256 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((22:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3367361/16777216) :=
  rpow_hi 22 (by norm_num) (133/256) 133 256 (3367361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 134 256 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((23:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1645243/8388608) :=
  rpow_hi 23 (by norm_num) (133/256) 133 256 (1645243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 134 256 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((24:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3218529/16777216) :=
  rpow_hi 24 (by norm_num) (133/256) 133 256 (3218529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (67/128) 134 256 (3111611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((25:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (787747/4194304) :=
  rpow_hi 25 (by norm_num) (133/256) 133 256 (787747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((6841324143/10000000000) ≤ Real.cos (837/1024) ∧ Real.cos (837/1024) ≤ (427582759/625000000)) ∧ ((1823394567/2500000000) ≤ Real.sin (837/1024) ∧ Real.sin (837/1024) ≤ (7293578269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((1361942137/5000000000) ≤ Real.cos (663/512) ∧ Real.cos (663/512) ≤ (108955371/400000000)) ∧ ((9621873749/10000000000) ≤ Real.sin (663/512) ∧ Real.sin (663/512) ≤ (7697499/8000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-158595973/2500000000) ≤ Real.cos (3347/2048) ∧ Real.cos (3347/2048) ≤ (-634383891/10000000000)) ∧ ((311870549/312500000) ≤ Real.sin (3347/2048) ∧ Real.sin (3347/2048) ≤ (9979857569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-3208858123/10000000000) ≤ Real.cos (1943/1024) ∧ Real.cos (1943/1024) ≤ (-1604429061/5000000000)) ∧ ((9471178889/10000000000) ≤ Real.sin (1943/1024) ∧ Real.sin (1943/1024) ≤ (947117889/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-1288572851/2500000000) ≤ Real.cos (2163/1024) ∧ Real.cos (2163/1024) ≤ (-5154291403/10000000000)) ∧ ((4284661017/5000000000) ≤ Real.sin (2163/1024) ∧ Real.sin (2163/1024) ≤ (1713864407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-6617488243/10000000000) ≤ Real.cos (2349/1024) ∧ Real.cos (2349/1024) ≤ (-3308744121/5000000000)) ∧ ((7497256121/10000000000) ≤ Real.sin (2349/1024) ∧ Real.sin (2349/1024) ≤ (3748628061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-1928222453/2500000000) ≤ Real.cos (5021/2048) ∧ Real.cos (5021/2048) ≤ (-7712889811/10000000000)) ∧ ((1591212799/2500000000) ≤ Real.sin (5021/2048) ∧ Real.sin (5021/2048) ≤ (6364851197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-8518649337/10000000000) ≤ Real.cos (5305/2048) ∧ Real.cos (5305/2048) ≤ (-1064831167/1250000000)) ∧ ((5237615247/10000000000) ≤ Real.sin (5305/2048) ∧ Real.sin (5305/2048) ≤ (327350953/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-9101140161/10000000000) ≤ Real.cos (5559/2048) ∧ Real.cos (5559/2048) ≤ (-28441063/31250000)) ∧ ((2071789551/5000000000) ≤ Real.sin (5559/2048) ∧ Real.sin (5559/2048) ≤ (4143579103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-4754086451/5000000000) ≤ Real.cos (5789/2048) ∧ Real.cos (5789/2048) ≤ (-9508172901/10000000000)) ∧ ((774380723/2500000000) ≤ Real.sin (5789/2048) ∧ Real.sin (5789/2048) ≤ (3097522893/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-122203999/125000000) ≤ Real.cos (375/128) ∧ Real.cos (375/128) ≤ (-9776319919/10000000000)) ∧ ((420645639/2000000000) ≤ Real.sin (375/128) ∧ Real.sin (375/128) ≤ (525807049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-9930852373/10000000000) ≤ Real.cos (6193/2048) ∧ Real.cos (6193/2048) ≤ (-2482713093/2500000000)) ∧ ((586977671/5000000000) ≤ Real.sin (6193/2048) ∧ Real.sin (6193/2048) ≤ (1173955343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-4997710321/5000000000) ≤ Real.cos (1593/512) ∧ Real.cos (1593/512) ≤ (-9995420641/10000000000)) ∧ ((302599087/10000000000) ≤ Real.sin (1593/512) ∧ Real.sin (1593/512) ≤ (18912443/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-1239938927/1250000000) ≤ Real.cos (3347/1024) ∧ Real.cos (3347/1024) ≤ (-1983902283/2000000000)) ∧ ((-1266212177/10000000000) ≤ Real.sin (3347/1024) ∧ Real.sin (3347/1024) ≤ (-79138261/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-9803162461/10000000000) ≤ Real.cos (6841/2048) ∧ Real.cos (6841/2048) ≤ (-490158123/500000000)) ∧ ((-394867359/2000000000) ≤ Real.sin (6841/2048) ∧ Real.sin (6841/2048) ≤ (-987168397/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-9647979813/10000000000) ≤ Real.cos (6979/2048) ∧ Real.cos (6979/2048) ≤ (-2411994953/2500000000)) ∧ ((-657480301/2500000000) ≤ Real.sin (6979/2048) ∧ Real.sin (6979/2048) ≤ (-2629921203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-1182715361/1250000000) ≤ Real.cos (7109/2048) ∧ Real.cos (7109/2048) ≤ (-9461722887/10000000000)) ∧ ((-1618317027/5000000000) ≤ Real.sin (7109/2048) ∧ Real.sin (7109/2048) ≤ (-3236634053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-4624268421/5000000000) ≤ Real.cos (7233/2048) ∧ Real.cos (7233/2048) ≤ (-9248536841/10000000000)) ∧ ((-760646207/2000000000) ≤ Real.sin (7233/2048) ∧ Real.sin (7233/2048) ≤ (-1901615517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-1802835893/2000000000) ≤ Real.cos (7351/2048) ∧ Real.cos (7351/2048) ≤ (-1126772433/1250000000)) ∧ ((-4329499807/10000000000) ≤ Real.sin (7351/2048) ∧ Real.sin (7351/2048) ≤ (-2164749903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-8764051849/10000000000) ≤ Real.cos (7463/2048) ∧ Real.cos (7463/2048) ≤ (-1095506481/1250000000)) ∧ ((-4815744511/10000000000) ≤ Real.sin (7463/2048) ∧ Real.sin (7463/2048) ≤ (-481574451/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-2125150941/2500000000) ≤ Real.cos (3785/1024) ∧ Real.cos (3785/1024) ≤ (-8500603763/10000000000)) ∧ ((-2633426269/5000000000) ≤ Real.sin (3785/1024) ∧ Real.sin (3785/1024) ≤ (-5266852537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-514067587/625000000) ≤ Real.cos (7673/2048) ∧ Real.cos (7673/2048) ≤ (-8225081391/10000000000)) ∧ ((-2843766697/5000000000) ≤ Real.sin (7673/2048) ∧ Real.sin (7673/2048) ≤ (-5687533393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-794064591/1000000000) ≤ Real.cos (1943/512) ∧ Real.cos (1943/512) ≤ (-7940645909/10000000000)) ∧ ((-6078333863/10000000000) ≤ Real.sin (1943/512) ∧ Real.sin (1943/512) ≤ (-3039166931/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-153067903/200000000) ≤ Real.cos (3933/1024) ∧ Real.cos (3933/1024) ≤ (-7653395149/10000000000)) ∧ ((-3218133881/5000000000) ≤ Real.sin (3933/1024) ∧ Real.sin (3933/1024) ≤ (-6436267761/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-1839987191/2500000000) ≤ Real.cos (7957/2048) ∧ Real.cos (7957/2048) ≤ (-7359948763/10000000000)) ∧ ((-6769871063/10000000000) ≤ Real.sin (7957/2048) ∧ Real.sin (7957/2048) ≤ (-3384935531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-3381258157/5000000000) ≤ Real.cos (4065/1024) ∧ Real.cos (4065/1024) ≤ (-6762516313/10000000000)) ∧ ((-3683353537/5000000000) ≤ Real.sin (4065/1024) ∧ Real.sin (4065/1024) ≤ (-7366707073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-6462219211/10000000000) ≤ Real.cos (2053/512) ∧ Real.cos (2053/512) ≤ (-646221921/1000000000)) ∧ ((-1526299091/2000000000) ≤ Real.sin (2053/512) ∧ Real.sin (2053/512) ≤ (-3815747727/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-1540776509/2500000000) ≤ Real.cos (8291/2048) ∧ Real.cos (8291/2048) ≤ (-1232621207/2000000000)) ∧ ((-7875031683/10000000000) ≤ Real.sin (8291/2048) ∧ Real.sin (8291/2048) ≤ (-3937515841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (133/256) 133 256 (1408901/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((31:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (713965/4194304) :=
  rpow_hi 31 (by norm_num) (33/64) 132 256 (713965/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (67/128) 134 256 (1524191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((26:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (385929/2097152) :=
  rpow_hi 26 (by norm_num) (133/256) 133 256 (385929/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (67/128) 134 256 (2988753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((27:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3027485/16777216) :=
  rpow_hi 27 (by norm_num) (133/256) 133 256 (3027485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (135/256) 135 256 (2085865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 134 256 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (135/256) 135 256 (2011339/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 134 256 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (135/256) 135 256 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 134 256 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (135/256) 135 256 (1882869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 134 256 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (135/256) 135 256 (913481/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 134 256 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (135/256) 135 256 (1775607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 134 256 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (135/256) 135 256 (864111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((20:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1748567/8388608) :=
  rpow_hi 20 (by norm_num) (67/128) 134 256 (1748567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (135/256) 135 256 (3368647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((21:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3408953/16777216) :=
  rpow_hi 21 (by norm_num) (67/128) 134 256 (3408953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (135/256) 135 256 (821753/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((22:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3326947/16777216) :=
  rpow_hi 22 (by norm_num) (67/128) 134 256 (3326947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 136 256 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((13:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4337995/16777216) :=
  rpow_hi 13 (by norm_num) (135/256) 135 256 (4337995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 136 256 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((14:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4171735/16777216) :=
  rpow_hi 14 (by norm_num) (135/256) 135 256 (4171735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 136 256 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((15:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4022683/16777216) :=
  rpow_hi 15 (by norm_num) (135/256) 135 256 (4022683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 136 256 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((16:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 16 (by norm_num) (135/256) 135 256 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 136 256 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((17:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3765743/16777216) :=
  rpow_hi 17 (by norm_num) (135/256) 135 256 (3765743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 136 256 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((18:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3653929/16777216) :=
  rpow_hi 18 (by norm_num) (135/256) 135 256 (3653929/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (135/256) 135 256 (401357/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((23:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1625215/8388608) :=
  rpow_hi 23 (by norm_num) (67/128) 134 256 (1625215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 136 256 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((19:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3551219/16777216) :=
  rpow_hi 19 (by norm_num) (135/256) 135 256 (3551219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 136 256 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((20:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3456449/16777216) :=
  rpow_hi 20 (by norm_num) (135/256) 135 256 (3456449/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨30, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2390657529/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4811407577/10000000000) := imul_nn (2390657529/5000000000) (4811407577/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5063576069/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2546741609/5000000000) := imul_nn (5063576069/10000000000) (2546741609/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7390657529/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14811407577/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5063576069/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2546741609/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (775819427/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1586712481/10000000000) := imul_nn (775819427/5000000000) (1586712481/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (678198073/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (545712813/1000000000) := imul_nn (678198073/1250000000) (545712813/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (2041619239/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8199060029/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10489160653/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2637652837/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-295838381/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3269087/125000000) := imul_px (-295838381/10000000000) (-3269087/125000000) hp4 hc4 (by norm_num)
  have hi4 : (971506183/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (977163779/2000000000) := imul_nn (971506183/2000000000) (977163779/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (16037115531/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8068296549/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (959168223/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15436430243/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1383482289/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-335558333/2500000000) := imul_px (-1383482289/10000000000) (-335558333/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4109896167/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2073335013/5000000000) := imul_nn (4109896167/10000000000) (2073335013/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7326816621/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7397179883/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3891317547/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19583100269/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2032481829/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-994593401/5000000000) := imul_px (-2032481829/10000000000) (-994593401/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3386230107/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1713671803/5000000000) := imul_nn (3386230107/10000000000) (1713671803/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12621151413/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3201293241/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11421408921/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (184083551/80000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1207648707/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-592656231/2500000000) := imul_px (-1207648707/5000000000) (-592656231/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2737618587/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (695391933/2500000000) := imul_nn (2737618587/10000000000) (695391933/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (10205853999/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (260863701/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25580436429/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25792011607/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2629473507/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2586086113/10000000000) := imul_px (-2629473507/10000000000) (-2586086113/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2173074159/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (443454301/2000000000) := imul_nn (2173074159/10000000000) (443454301/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1894095123/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7848461927/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6938377647/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3501160389/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2735205891/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2694086751/10000000000) := imul_px (-2735205891/10000000000) (-2694086751/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (843121243/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (864594571/5000000000) := imul_nn (843121243/5000000000) (864594571/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4841174601/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (644296897/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14719876537/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14869236127/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2769736453/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2730729033/10000000000) := imul_px (-2769736453/10000000000) (-2730729033/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (633517753/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (654509181/5000000000) := imul_nn (633517753/5000000000) (654509181/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (517859537/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2423646143/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1535339429/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3880936327/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-689140171/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-544007293/2000000000) := imul_px (-689140171/2500000000) (-544007293/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (452964173/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (236656631/2500000000) := imul_nn (452964173/5000000000) (236656631/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-85640317/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-148195161/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15806358463/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1599705857/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-169459451/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1338914589/5000000000) := imul_px (-169459451/625000000) (-1338914589/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (118766833/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (631962497/10000000000) := imul_nn (118766833/2000000000) (631962497/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-424559219/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-5948439/20000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32206551091/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32626079637/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2644212467/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1306814157/5000000000) := imul_px (-2644212467/10000000000) (-1306814157/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (325665653/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (361214123/10000000000) := imul_nn (325665653/10000000000) (361214123/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6040686219/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2793923907/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4066527093/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (103085293/31250000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2562986497/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-316906763/1250000000) := imul_px (-2562986497/10000000000) (-316906763/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (92821509/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (126500403/10000000000) := imul_nn (92821509/10000000000) (126500403/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2150918179/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4061550959/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32625038253/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33113794163/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2473834633/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-6116339/25000000) := imul_px (-2473834633/10000000000) (-6116339/25000000) hp15 hc15 (by norm_num)
  have hi15 : (-55173111/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-38677133/5000000000) := imul_px (-55173111/5000000000) (-38677133/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11077507349/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5284818759/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32514692031/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33036439897/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1190117621/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2350903257/10000000000) := imul_px (-1190117621/5000000000) (-2350903257/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-36121511/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-10167003/400000000) := imul_px (-36121511/1250000000) (-10167003/400000000) hp16 hs16 (by norm_num)
  have hS16 : (-13457742591/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-516821631/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32225719943/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16391132411/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2283609389/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-563170993/2500000000) := imul_px (-2283609389/10000000000) (-563170993/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-55307971/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-101734737/2500000000) := imul_px (-55307971/1250000000) (-101734737/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-787067599/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15173224747/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1271330247/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16187662937/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-13658813/62500000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2153153697/10000000000) := imul_px (-13658813/62500000) (-2153153697/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-577763753/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-541542069/10000000000) := imul_px (-577763753/10000000000) (-541542069/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-896338103/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-4331594611/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15602746211/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6366756761/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1809063/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1816409/524288) := imul_nn (1809063/524288) (1816409/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7081/2048) (3673/524288) (by norm_num) hx19
  have hc19 : (-9526854603/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4741544157/5000000000) := cos_encl2 _ (7081/2048) (isub (-9526854603/10000000000) (-4741544157/5000000000) (imul_py (-4752544043/5000000000) (-9504854831/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-21766517/10000000000) (21766517/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-396695727/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1520155069/5000000000) := sin_encl2 _ (7081/2048) (iadd (-396695727/1250000000) (-1520155069/5000000000) (imul_py (-31069761/100000000) (-1553449927/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-16647429/2500000000) (16647429/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2087336669/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-513495951/2500000000) := imul_px (-2087336669/10000000000) (-513495951/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-173832303/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-20578567/312500000) := imul_px (-173832303/2500000000) (-20578567/312500000) hp19 hs19 (by norm_num)
  have hS19 : (-20014098729/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2422545281/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3051016321/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (31175269661/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3681015/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3695881/1048576) := imul_nn (3681015/1048576) (3695881/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1801/512) (7433/1048576) (by norm_num) hx20
  have hc20 : (-9327491/10000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1855039937/2000000000) := cos_encl2 _ (1801/512) (isub (-9327491/10000000) (-1855039937/2000000000) (imul_py (-9301462191/10000000000) (-4650614247/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-26028809/10000000000) (26028809/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3737828313/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3605866227/10000000000) := sin_encl2 _ (1801/512) (iadd (-3737828313/10000000000) (-3605866227/10000000000) (imul_py (-1835946699/5000000000) (-1835900571/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13186983/2000000000) (13186983/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-995156867/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1956127531/10000000000) := imul_px (-995156867/5000000000) (-1956127531/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-398791649/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-76047249/1000000000) := imul_px (-398791649/5000000000) (-76047249/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-22004412463/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21336489779/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (3714072489/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (30414797171/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1870315/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1878037/524288) := imul_nn (1870315/524288) (1878037/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7321/2048) (3861/524288) (by norm_num) hx21
  have hc21 : (-9107538333/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9045476551/10000000000) := cos_encl2 _ (7321/2048) (isub (-9107538333/10000000000) (-9045476551/10000000000) (imul_py (-1815326101/2000000000) (-9076384379/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-7726957/2500000000) (7726957/2500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2131919587/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2065019897/5000000000) := sin_encl2 _ (7321/2048) (iadd (-2131919587/5000000000) (-2065019897/5000000000) (imul_py (-1049249097/2500000000) (-209844129/500000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-33421393/5000000000) (33421393/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-947549617/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-116245709/625000000) := imul_px (-947549617/5000000000) (-116245709/625000000) hp21 hc21 (by norm_num)
  have hi21 : (-8872209/100000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-84921899/1000000000) := imul_px (-8872209/100000000) (-84921899/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23899511697/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23196421123/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (7206339753/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (29565578181/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3797925/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3813467/1048576) := imul_nn (3797925/1048576) (3813467/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7433/2048) (7771/1048576) (by norm_num) hx22
  have hc22 : (-2217096619/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8798675327/10000000000) := cos_encl2 _ (7433/2048) (isub (-2217096619/2500000000) (-8798675327/10000000000) (imul_py (-1766730439/2000000000) (-1104176201/1250000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34734281/10000000000) (34734281/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1188079749/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4621257839/10000000000) := sin_encl2 _ (7433/2048) (iadd (-1188079749/2500000000) (-4621257839/10000000000) (imul_py (-1171713193/2500000000) (-4686724063/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-4091639/625000000) (4091639/625000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1801599271/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1765982637/10000000000) := imul_px (-1801599271/10000000000) (-1765982637/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-965426401/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-927532929/10000000000) := imul_px (-965426401/10000000000) (-927532929/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-3212638871/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-312030047/125000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (27859932611/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (7159511313/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3852653/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3868307/1048576) := imul_nn (3852653/1048576) (3868307/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1885/512) (7827/1048576) (by norm_num) hx23
  have hc23 : (-172304409/200000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8538220941/10000000000) := cos_encl2 _ (1885/512) (isub (-172304409/200000000) (-8538220941/10000000000) (imul_py (-4288420083/5000000000) (-343064049/400000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-9595071/2500000000) (9595071/2500000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-650724051/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5077607079/10000000000) := sin_encl2 _ (1885/512) (iadd (-650724051/1250000000) (-5077607079/10000000000) (imul_py (-2570885683/5000000000) (-5141628121/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-32010521/5000000000) (32010521/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1710510819/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1674583779/10000000000) := imul_px (-1710510819/10000000000) (-1674583779/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-516792593/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-995860673/10000000000) := imul_px (-516792593/5000000000) (-995860673/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-27411621787/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26636987539/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (1073053897/400000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (27642184579/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (488149/131072) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (490155/131072) := imul_nn (488149/131072) (490155/131072) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7643/2048) (1003/131072) (by norm_num) hx24
  have hc24 : (-1670021089/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-413233511/500000000) := cos_encl2 _ (7643/2048) (isub (-1670021089/2000000000) (-413233511/500000000) (imul_py (-166150189/200000000) (-1661453243/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8519199/2000000000) (8519199/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-703751791/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2751354263/5000000000) := sin_encl2 _ (7643/2048) (iadd (-703751791/1250000000) (-2751354263/5000000000) (imul_py (-5566442917/10000000000) (-5566279937/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-63571411/10000000000) (63571411/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1621887933/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-792742951/5000000000) := imul_px (-1621887933/10000000000) (-792742951/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-54677467/500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1055633989/10000000000) := imul_px (-54677467/500000000) (-1055633989/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-725837743/250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28222473441/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (5146559617/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (2658655059/1000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (1977677/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1985715/524288) := imul_nn (1977677/524288) (1985715/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7741/2048) (4019/524288) (by norm_num) hx25
  have hc25 : (-8077406371/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7985835173/10000000000) := cos_encl2 _ (7741/2048) (isub (-8077406371/10000000000) (-7985835173/10000000000) (imul_py (-8031738763/10000000000) (-8031502781/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-5708451/1250000000) (5708451/1250000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3009507589/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5895703399/10000000000) := sin_encl2 _ (7741/2048) (iadd (-3009507589/5000000000) (-5895703399/10000000000) (imul_py (-5957446807/10000000000) (-595727177/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-61568371/10000000000) (61568371/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-192030197/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1499845437/10000000000) := imul_px (-192030197/1250000000) (-1499845437/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-572378121/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1107291053/10000000000) := imul_px (-572378121/5000000000) (-1107291053/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-119413091/39062500) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-14861159439/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (24588041843/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (25479259537/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1000869/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1004891/262144) := imul_nn (1000869/262144) (1004891/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7835/2048) (2011/262144) (by norm_num) hx26
  have hc26 : (-3899209611/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-770123003/1000000000) := cos_encl2 _ (7835/2048) (isub (-3899209611/5000000000) (-770123003/1000000000) (imul_py (-7749938647/10000000000) (-1549942121/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-1939223/400000000) (1939223/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-637914011/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6260049073/10000000000) := sin_encl2 _ (7835/2048) (iadd (-637914011/1000000000) (-6260049073/10000000000) (imul_py (-631968757/1000000000) (-6319501613/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-2972627/500000000) (2972627/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-726743631/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-177152347/1250000000) := imul_px (-726743631/5000000000) (-177152347/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (-594479383/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-230401093/2000000000) := imul_px (-594479383/5000000000) (-230401093/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16011619279/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-15569768827/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (23399083077/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (3040906759/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1012481/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1016575/262144) := imul_nn (1012481/262144) (1016575/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3963/1024) (2047/262144) (by norm_num) hx27
  have hc27 : (-469597699/625000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-463085001/625000000) := cos_encl2 _ (3963/1024) (isub (-469597699/625000000) (-463085001/625000000) (imul_py (-466348459/625000000) (-466334241/625000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-81231/15625000) (81231/15625000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3357979697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3299613113/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3357979697/5000000000) (-3299613113/5000000000) (imul_py (-66576943/100000000) (-166437283/250000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-29132547/5000000000) (29132547/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-137340721/1000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-133703287/1000000000) := imul_px (-137340721/1000000000) (-133703287/1000000000) hp27 hc27 (by norm_num)
  have hi27 : (-245522579/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-148855339/1250000000) := imul_px (-245522579/2000000000) (-148855339/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (-4174580721/1250000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8119142631/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (11085735091/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (144602571/62500000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (255895/65536) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (256937/65536) := imul_nn (255895/65536) (256937/65536) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8013/2048) (521/65536) (by norm_num) hx28
  have hc28 : (-1806876447/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7116481363/10000000000) := cos_encl2 _ (8013/2048) (isub (-1806876447/2500000000) (-7116481363/10000000000) (imul_py (-1434421379/2000000000) (-112060629/156250000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-55398893/10000000000) (55398893/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1756395229/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6911326659/10000000000) := sin_encl2 _ (8013/2048) (iadd (-1756395229/2500000000) (-6911326659/10000000000) (imul_py (-6968563891/10000000000) (-1742085921/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2280681/400000000) (2280681/400000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1296575961/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1260146897/10000000000) := imul_px (-1296575961/10000000000) (-1260146897/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1260351717/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-244763849/2000000000) := imul_px (-1260351717/10000000000) (-244763849/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (-34693221729/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-33736717421/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4182223693/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4382518423/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4137733/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4154619/1048576) := imul_nn (4137733/1048576) (4154619/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4049/1024) (8443/1048576) (by norm_num) hx29
  have hc29 : (-3467624363/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3409055119/5000000000) := cos_encl2 _ (4049/1024) (isub (-3467624363/5000000000) (-3409055119/5000000000) (imul_py (-6876790943/10000000000) (-6876568021/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-58457783/10000000000) (58457783/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7315518861/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3602270713/5000000000) := sin_encl2 _ (4049/1024) (iadd (-7315518861/10000000000) (-3602270713/5000000000) (imul_py (-3630073909/5000000000) (-7259912469/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-55371043/10000000000) (55371043/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-48873491/400000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-592750793/5000000000) := imul_px (-48873491/400000000) (-592750793/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1288832453/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-62634623/500000000) := imul_px (-1288832453/10000000000) (-62634623/500000000) hp29 hs29 (by norm_num)
  have hS29 : (-8978764751/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-34922219007/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4905571503/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4131979931/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4179187/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4196109/1048576) := imul_nn (4179187/1048576) (4196109/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8179/2048) (8461/1048576) (by norm_num) hx30
  have hc30 : (-1329014817/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3261699203/5000000000) := cos_encl2 _ (8179/2048) (isub (-1329014817/2000000000) (-3261699203/5000000000) (imul_py (-3292171711/5000000000) (-6584129069/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-60730663/10000000000) (60730663/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3789755517/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7473007373/10000000000) := sin_encl2 _ (8179/2048) (iadd (-3789755517/5000000000) (-7473007373/10000000000) (imul_py (-3763190857/5000000000) (-7526136693/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-1328233/250000000) (1328233/250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-575214123/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1114455991/10000000000) := imul_px (-575214123/5000000000) (-1114455991/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1312202613/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-159585873/1250000000) := imul_px (-1312202613/10000000000) (-159585873/1250000000) hp30 hs30 (by norm_num)
  have hS30 : (-148261949/40000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-18018337499/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (18310083399/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (19383212671/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (1731449619/1000000000) (17953595387/10000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (21457128983/10000000000) (22805561159/10000000000) hT hI30 (by norm_num)
  have e3 := icmul (-1725642369/500000000) (-3343367973/1000000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (4258777793/10000000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (457842301/625000000) := iadd (4258777793/10000000000) (457842301/625000000) (iadd (38771625173/10000000000) (20379578273/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-43609862343/10000000000) (-42230478513/10000000000) hT hS30 (by norm_num)
  have f2 := imul_py (-4694371819/5000000000) (-8797422883/10000000000) hM hI30 (by norm_num)
  have f3 := icmul (-3936607839/1000000000) (-478757619/125000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (174408503/500000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (1304868703/2000000000) := isub (174408503/500000000) (1304868703/2000000000) (isub (-1740621973/500000000) (-262733879/80000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4258777793/10000000000)^2 ≤ PRe 30 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (174408503/500000000)^2 ≤ PIm 30 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 30 σ t (33/64) (133/256) (753/640) (2904555/16777216) (4258777793/10000000000) (174408503/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨25, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp87 rp88 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2384193387/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (937187/1953125) := imul_nn (2384193387/5000000000) (937187/1953125) hp2 hc2 (by norm_num)
  have hi2 : (201995383/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (634963793/1250000000) := imul_nn (201995383/400000000) (634963793/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7384193387/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2890312/1953125) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (201995383/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (634963793/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1544994467/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1579917673/10000000000) := imul_nn (1544994467/10000000000) (1579917673/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5402351289/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (543375897/1000000000) := imul_nn (5402351289/10000000000) (543375897/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (16313381241/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16378315113/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1306529483/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5256734657/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp91 rp92 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-73560167/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-32514321/1250000000) := imul_px (-73560167/2500000000) (-32514321/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4831297523/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (971886481/2000000000) := imul_nn (4831297523/10000000000) (971886481/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (16019140573/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3223640109/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15283533387/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15372901719/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp93 rp94 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1374811739/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-666910703/5000000000) := imul_px (-1374811739/10000000000) (-666910703/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4084138987/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2060341023/5000000000) := imul_nn (4084138987/10000000000) (2060341023/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7322164417/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14784379139/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9683836187/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3898716753/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp95 rp96 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-403661221/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1975312737/10000000000) := imul_px (-403661221/2000000000) (-1975312737/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (420326503/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (680687859/2000000000) := imul_nn (420326503/1250000000) (680687859/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (12626022729/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6404533201/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11365142199/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1144851153/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp97 rp98 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-599251959/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-147042083/625000000) := imul_px (-599251959/2500000000) (-147042083/625000000) hp7 hc7 (by norm_num)
  have hi7 : (1358443963/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2760504611/10000000000) := imul_nn (1358443963/5000000000) (2760504611/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10229014893/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5228196537/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6361793081/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25657527671/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2608201021/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-641291289/2500000000) := imul_px (-2608201021/10000000000) (-641291289/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (269436799/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2199333741/10000000000) := imul_nn (269436799/1250000000) (2199333741/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (476300867/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3945613959/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6900666679/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6964215353/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp101 rp102 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-542366039/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-667765653/2500000000) := imul_px (-542366039/2000000000) (-667765653/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1671831561/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (214301387/1250000000) := imul_nn (1671831561/10000000000) (214301387/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (4908983677/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2610082653/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29274498277/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7392818127/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1372467853/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1353138947/5000000000) := imul_px (-1372467853/5000000000) (-1353138947/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (627845191/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (648648581/5000000000) := imul_nn (627845191/5000000000) (648648581/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2164047971/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (628471853/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30530188659/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3086856967/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2730860893/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1347338719/5000000000) := imul_px (-2730860893/10000000000) (-1347338719/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (448741167/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (234450249/2500000000) := imul_nn (448741167/5000000000) (234450249/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-283406461/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-90395013/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31427670993/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15903185333/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp107 rp108 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2685160321/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-4143691/15625000) := imul_px (-2685160321/10000000000) (-4143691/15625000) hp12 hc12 (by norm_num)
  have hi12 : (147024481/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (156464479/2500000000) := imul_nn (147024481/2500000000) (156464479/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-3251973243/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1416376133/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32015768917/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16216114291/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-327231471/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-517514463/2000000000) := imul_px (-327231471/1250000000) (-517514463/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (322419/10000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (71522621/2000000000) := imul_nn (322419/10000000) (71522621/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5869825011/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5420324581/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32338187917/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32789841687/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp111 rp112 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-126835031/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-501850573/2000000000) := imul_px (-126835031/500000000) (-501850573/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (91869543/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (6260151/500000000) := imul_nn (91869543/10000000000) (6260151/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-8406525631/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3964788723/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1621502873/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32915044707/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp113 rp114 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-76493857/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2420791751/10000000000) := imul_px (-76493857/312500000) (-2420791751/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-109185091/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-765403/100000000) := imul_px (-109185091/10000000000) (-765403/100000000) hp15 hs15 (by norm_num)
  have hS15 : (-2170865811/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10350369197/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32320872369/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32838504407/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1177297539/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2325579581/10000000000) := imul_px (-1177297539/5000000000) (-2325579581/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-17866203/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-251437129/10000000000) := imul_px (-17866203/625000000) (-251437129/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13208924133/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6337974389/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32035013121/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16293533639/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp117 rp118 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1129237971/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2227889949/10000000000) := imul_px (-1129237971/5000000000) (-2227889949/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-437594003/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-20123/500000) := imul_px (-437594003/10000000000) (-20123/500000) hp17 hs17 (by norm_num)
  have hS17 : (-618696003/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14903838727/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15798709559/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16092303639/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp119 rp120 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2160874459/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1064489969/5000000000) := imul_px (-2160874459/10000000000) (-1064489969/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-571277193/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-535462101/10000000000) := imul_px (-571277193/10000000000) (-535462101/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8814137267/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3406563733/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1241045677/400000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (31649145177/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp121 rp122 h1 h2
  have hx19 : (1809063/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1816409/524288) := imul_nn (1809063/524288) (1816409/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7081/2048) (3673/524288) (by norm_num) hx19
  have hc19 : (-9526854603/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4741544157/5000000000) := cos_encl2 _ (7081/2048) (isub (-9526854603/10000000000) (-4741544157/5000000000) (imul_py (-4752544043/5000000000) (-9504854831/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-21766517/10000000000) (21766517/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-396695727/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1520155069/5000000000) := sin_encl2 _ (7081/2048) (iadd (-396695727/1250000000) (-1520155069/5000000000) (imul_py (-31069761/100000000) (-1553449927/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-16647429/2500000000) (16647429/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1031733089/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-507623713/2500000000) := imul_px (-1031733089/5000000000) (-507623713/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-171844381/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-325491753/5000000000) := imul_px (-171844381/2500000000) (-325491753/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2461467589/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19063313517/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (30338764401/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30998161671/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp123 rp124 h1 h2
  have hx20 : (3681015/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3695881/1048576) := imul_nn (3681015/1048576) (3695881/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1801/512) (7433/1048576) (by norm_num) hx20
  have hc20 : (-9327491/10000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1855039937/2000000000) := cos_encl2 _ (1801/512) (isub (-9327491/10000000) (-1855039937/2000000000) (imul_py (-9301462191/10000000000) (-4650614247/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-26028809/10000000000) (26028809/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3737828313/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3605866227/10000000000) := sin_encl2 _ (1801/512) (iadd (-3737828313/10000000000) (-3605866227/10000000000) (imul_py (-1835946699/5000000000) (-1835900571/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13186983/2000000000) (13186983/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-983579241/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-96668511/500000000) := imul_px (-983579241/5000000000) (-96668511/500000000) hp20 hc20 (by norm_num)
  have hi20 : (-788304237/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-37581263/500000000) := imul_px (-788304237/10000000000) (-37581263/500000000) hp20 hs20 (by norm_num)
  have hS20 : (-10829449597/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20996683737/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7387615041/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (30246536411/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp125 rp126 h1 h2
  have hx21 : (1870315/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1878037/524288) := imul_nn (1870315/524288) (1878037/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7321/2048) (3861/524288) (by norm_num) hx21
  have hc21 : (-9107538333/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9045476551/10000000000) := cos_encl2 _ (7321/2048) (isub (-9107538333/10000000000) (-9045476551/10000000000) (imul_py (-1815326101/2000000000) (-9076384379/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-7726957/2500000000) (7726957/2500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2131919587/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2065019897/5000000000) := sin_encl2 _ (7321/2048) (iadd (-2131919587/5000000000) (-2065019897/5000000000) (imul_py (-1049249097/2500000000) (-209844129/500000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-33421393/5000000000) (33421393/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-936347603/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-229742819/1250000000) := imul_px (-936347603/5000000000) (-229742819/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-876732097/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-839179211/10000000000) := imul_px (-876732097/10000000000) (-839179211/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-29414493/12500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22834626289/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (28673728067/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (73518393/25000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp127 rp128 h1 h2
  have hx22 : (3797925/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3813467/1048576) := imul_nn (3797925/1048576) (3813467/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7433/2048) (7771/1048576) (by norm_num) hx22
  have hc22 : (-2217096619/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8798675327/10000000000) := cos_encl2 _ (7433/2048) (isub (-2217096619/2500000000) (-8798675327/10000000000) (imul_py (-1766730439/2000000000) (-1104176201/1250000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34734281/10000000000) (34734281/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1188079749/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4621257839/10000000000) := sin_encl2 _ (7433/2048) (iadd (-1188079749/2500000000) (-4621257839/10000000000) (imul_py (-1171713193/2500000000) (-4686724063/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-4091639/625000000) (4091639/625000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1779977009/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1744787841/10000000000) := imul_px (-1779977009/10000000000) (-1744787841/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-953839639/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-229100239/2500000000) := imul_px (-953839639/10000000000) (-229100239/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-25311571409/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2457941413/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6929972107/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (7122739061/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp129 rp130 h1 h2
  have hx23 : (3852653/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3868307/1048576) := imul_nn (3852653/1048576) (3868307/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1885/512) (7827/1048576) (by norm_num) hx23
  have hc23 : (-172304409/200000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8538220941/10000000000) := cos_encl2 _ (1885/512) (isub (-172304409/200000000) (-8538220941/10000000000) (imul_py (-4288420083/5000000000) (-343064049/400000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-9595071/2500000000) (9595071/2500000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-650724051/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5077607079/10000000000) := sin_encl2 _ (1885/512) (iadd (-650724051/1250000000) (-5077607079/10000000000) (imul_py (-2570885683/5000000000) (-5141628121/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-32010521/5000000000) (32010521/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-211211013/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-66167943/400000000) := imul_px (-211211013/1250000000) (-66167943/400000000) hp23 hc23 (by norm_num)
  have hi23 : (-1021002951/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-491868883/5000000000) := imul_px (-1021002951/10000000000) (-491868883/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-27001259513/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-5246722541/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (26698885477/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (13753609239/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp131 rp132 h1 h2
  have hx24 : (488149/131072) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (490155/131072) := imul_nn (488149/131072) (490155/131072) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7643/2048) (1003/131072) (by norm_num) hx24
  have hc24 : (-1670021089/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-413233511/500000000) := cos_encl2 _ (7643/2048) (isub (-1670021089/2000000000) (-413233511/500000000) (imul_py (-166150189/200000000) (-1661453243/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8519199/2000000000) (8519199/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-703751791/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2751354263/5000000000) := sin_encl2 _ (7643/2048) (iadd (-703751791/1250000000) (-2751354263/5000000000) (imul_py (-5566442917/10000000000) (-5566279937/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-63571411/10000000000) (63571411/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-800939099/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1565924743/10000000000) := imul_px (-800939099/5000000000) (-1565924743/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1080057883/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-521304977/5000000000) := imul_px (-1080057883/10000000000) (-521304977/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28603137711/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-3474942181/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (12809413797/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (6616152131/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp133 rp134 h1 h2
  have hx25 : (1977677/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1985715/524288) := imul_nn (1977677/524288) (1985715/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7741/2048) (4019/524288) (by norm_num) hx25
  have hc25 : (-8077406371/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7985835173/10000000000) := cos_encl2 _ (7741/2048) (isub (-8077406371/10000000000) (-7985835173/10000000000) (imul_py (-8031738763/10000000000) (-8031502781/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-5708451/1250000000) (5708451/1250000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3009507589/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5895703399/10000000000) := sin_encl2 _ (7741/2048) (iadd (-3009507589/5000000000) (-5895703399/10000000000) (imul_py (-5957446807/10000000000) (-595727177/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-61568371/10000000000) (61568371/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1517046127/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-740552323/5000000000) := imul_px (-1517046127/10000000000) (-740552323/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1130452431/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1093455287/10000000000) := imul_px (-1130452431/10000000000) (-1093455287/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-15060091919/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-14640321047/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (24488375163/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (25371153237/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_nx (13954055997/10000000000) (14471807079/10000000000) hM hS25 (by norm_num)
  have e2 := imul_nn (7174328661/2500000000) (29850747481/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (-1517046127/400000000) (-740552323/200000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (2362608733/5000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (729493841/1000000000) := iadd (2362608733/5000000000) (729493841/1000000000) (iadd (42651370641/10000000000) (138507983/31250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-35438278797/10000000000) (-34313252453/10000000000) hT hS25 (by norm_num)
  have f2 := imul_py (-6095023141/5000000000) (-1458780161/1250000000) hM hI25 (by norm_num)
  have f3 := icmul (-1130452431/400000000) (-1093455287/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (1784172333/5000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (1534526151/2500000000) := isub (1784172333/5000000000) (1534526151/2500000000) (isub (-23768037509/10000000000) (-22123206171/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2362608733/5000000000)^2 ≤ PRe 25 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1784172333/5000000000)^2 ≤ PIm 25 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 25 σ t (133/256) (67/128) (753/640) (787747/4194304) (2362608733/5000000000) (1784172333/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨31, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt135.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt135.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (38104517/80000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4794886587/10000000000) := imul_nn (38104517/80000000) (4794886587/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1015828017/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (638830993/1250000000) := imul_nn (1015828017/2000000000) (638830993/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (118104517/80000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14794886587/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1015828017/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (638830993/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt136.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1523941693/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (97577401/625000000) := imul_nn (1523941693/10000000000) (97577401/625000000) hp3 hc3 (by norm_num)
  have hi3 : (5432906767/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (683124729/1250000000) := imul_nn (5432906767/10000000000) (683124729/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8143503159/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16356125003/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2628011713/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (660977861/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt137.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-32642863/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-58554067/2000000000) := imul_px (-32642863/1000000000) (-58554067/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2427796147/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2442012807/5000000000) := imul_nn (2427796147/5000000000) (2442012807/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1995072211/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4015838667/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7683819573/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1545967139/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt138.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1415337473/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-343699039/2500000000) := imul_px (-1415337473/10000000000) (-343699039/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (819834217/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (827170207/2000000000) := imul_nn (819834217/2000000000) (827170207/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (2909048043/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (918034907/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19466810231/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (783820897/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt139.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt139.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt139.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt139.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-206046449/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2017620801/10000000000) := imul_px (-206046449/1000000000) (-2017620801/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1684756249/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (852611393/2500000000) := imul_nn (1684756249/5000000000) (852611393/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (499391029/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12670937711/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22836322729/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23005967997/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2439087039/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-598788881/2500000000) := imul_px (-2439087039/10000000000) (-598788881/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1358382261/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (690036611/2500000000) := imul_nn (1358382261/5000000000) (690036611/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (5022844343/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10275782187/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25553087251/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25766114441/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt141.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt141.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt141.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt141.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2650782059/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-651850161/2500000000) := imul_px (-2650782059/10000000000) (-651850161/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1073726467/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1095876471/5000000000) := imul_nn (1073726467/5000000000) (1095876471/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7394906627/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7668381543/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5540108037/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27957867383/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt142.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt142.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt142.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt142.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-68810611/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1355800589/5000000000) := imul_px (-68810611/250000000) (-1355800589/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (331694559/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (340221937/2000000000) := imul_nn (331694559/2000000000) (340221937/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (4642482187/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (991356073/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1467950649/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7414744267/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt143.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt143.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt143.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt143.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1391687103/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-686110677/2500000000) := imul_px (-1391687103/5000000000) (-686110677/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1237337409/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (639742107/5000000000) := imul_nn (1237337409/10000000000) (639742107/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1859107981/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2212337657/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30596350389/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15469230641/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt144.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt144.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt144.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt144.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2766665151/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2730387821/10000000000) := imul_px (-2766665151/10000000000) (-2730387821/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (87517743/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (91575849/1000000000) := imul_nn (87517743/1000000000) (91575849/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (-90755717/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-129512541/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31471527819/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7963554943/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt145.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt145.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt145.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt145.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2718233107/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2684937321/10000000000) := imul_px (-2718233107/10000000000) (-2684937321/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (112427601/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (300211957/5000000000) := imul_nn (112427601/2000000000) (300211957/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3625790277/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-640597497/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1001052057/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16227321843/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt146.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-264802999/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-65444993/250000000) := imul_px (-264802999/1000000000) (-65444993/250000000) hp13 hc13 (by norm_num)
  have hi13 : (293694117/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (328953893/10000000000) := imul_nn (293694117/10000000000) (328953893/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6273820267/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1164157441/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32327359941/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32783597579/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt147.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt147.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt147.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt147.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-320495627/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2536645867/10000000000) := imul_px (-320495627/1250000000) (-2536645867/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (60792889/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (93787667/10000000000) := imul_nn (60792889/10000000000) (93787667/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8837785283/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-522339567/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3238815283/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16438692623/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt148.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt148.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt148.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt148.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2472642681/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1222476253/5000000000) := imul_px (-2472642681/10000000000) (-1222476253/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-141724669/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-54212233/5000000000) := imul_px (-141724669/10000000000) (-54212233/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2827606991/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5401192789/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32246428161/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1638448039/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt149.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt149.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt149.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt149.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-475346233/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-234713727/1000000000) := imul_px (-475346233/2000000000) (-234713727/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (-318725101/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-35554443/1250000000) := imul_px (-318725101/10000000000) (-35554443/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-13687159129/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-410922589/312500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (1596385153/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8121131309/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt150.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt150.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt150.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt150.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-142363139/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2246450381/10000000000) := imul_px (-142363139/625000000) (-2246450381/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-118440191/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-218790651/5000000000) := imul_px (-118440191/2500000000) (-218790651/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15964969353/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15395973229/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3931742787/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16023471967/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt151.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt151.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt151.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt151.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-435558161/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1072534279/5000000000) := imul_px (-435558161/2000000000) (-1072534279/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-607748883/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-17836503/312500000) := imul_px (-607748883/10000000000) (-17836503/312500000) hp18 hs18 (by norm_num)
  have hS18 : (-9071380079/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-17541041787/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30846193413/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15738087919/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt152.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt152.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt152.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt152.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2077978903/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-511112643/2500000000) := imul_px (-2077978903/10000000000) (-511112643/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-180877157/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-686823087/10000000000) := imul_px (-180877157/2500000000) (-686823087/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20220739061/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19585492359/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (6024536957/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30789352751/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt153.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt153.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt153.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt153.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1979205949/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-486195701/2500000000) := imul_px (-1979205949/10000000000) (-486195701/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-825496267/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-24633799/312500000) := imul_px (-825496267/10000000000) (-24633799/312500000) hp20 hs20 (by norm_num)
  have hS20 : (-2219994501/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21530275163/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14648594259/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (30001071183/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3756073/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3771351/1048576) := imul_nn (3756073/1048576) (3771351/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7351/2048) (7639/1048576) (by norm_num) hx21
  have hc21 : (-9045720383/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8982399341/10000000000) := cos_encl2 _ (7351/2048) (isub (-9045720383/10000000000) (-8982399341/10000000000) (imul_py (-1802835893/2000000000) (-9013940259/10000000000) pt154.1 hd21.1 (by norm_num)) (imul_nx (-15770459/5000000000) (15770459/5000000000) pt154.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-439516917/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4263715553/10000000000) := sin_encl2 _ (7351/2048) (iadd (-439516917/1000000000) (-4263715553/10000000000) (imul_py (-4329499807/10000000000) (-1082346229/2500000000) pt154.2 hd21.1 (by norm_num)) (imul_nx (-65669363/10000000000) (65669363/10000000000) pt154.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1882236137/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-369392281/2000000000) := imul_px (-1882236137/10000000000) (-369392281/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-228637021/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-876705407/10000000000) := imul_px (-228637021/2500000000) (-876705407/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-24082181147/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2922154571/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (14191320217/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1820272861/625000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (953363/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (957165/262144) := imul_nn (953363/262144) (957165/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7463/2048) (1901/262144) (by norm_num) hx22
  have hc22 : (-4399487187/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4364449441/5000000000) := cos_encl2 _ (7463/2048) (isub (-4399487187/5000000000) (-4364449441/5000000000) (imul_py (-8764051849/10000000000) (-8763821407/10000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-1396901/400000000) (1396901/400000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1219824783/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-148501977/312500000) := sin_encl2 _ (7463/2048) (iadd (-1219824783/2500000000) (-148501977/312500000) (imul_py (-4815744511/10000000000) (-963123577/2000000000) pt155.2 hd22.1 (by norm_num)) (imul_nx (-63554621/10000000000) (63554621/10000000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1787498307/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-875988901/5000000000) := imul_px (-1787498307/10000000000) (-875988901/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-991222223/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-476893447/5000000000) := imul_px (-991222223/10000000000) (-476893447/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-12934839727/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2512921437/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (27391418211/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (14085289441/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3867961/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3883719/1048576) := imul_nn (3867961/1048576) (3883719/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3785/1024) (7879/1048576) (by norm_num) hx23
  have hc23 : (-4270089447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-423039433/500000000) := cos_encl2 _ (3785/1024) (isub (-4270089447/5000000000) (-423039433/500000000) (imul_py (-2125150941/2500000000) (-850036379/1000000000) pt156.1 hd23.1 (by norm_num)) (imul_nx (-3957513/1000000000) (3957513/1000000000) pt156.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-213229043/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1300707579/2500000000) := sin_encl2 _ (3785/1024) (iadd (-213229043/400000000) (-1300707579/2500000000) (imul_py (-2633426269/5000000000) (-5266703853/10000000000) pt156.2 hd23.1 (by norm_num)) (imul_nx (-63873537/10000000000) (63873537/10000000000) pt156.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1695611677/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-207424643/1250000000) := imul_px (-1695611677/10000000000) (-207424643/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-1058390169/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-20408409/200000000) := imul_px (-1058390169/10000000000) (-20408409/200000000) hp23 hs23 (by norm_num)
  have hS23 : (-27565291131/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13394305757/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (13166514021/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (848442451/312500000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3920717/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3936435/1048576) := imul_nn (3920717/1048576) (3936435/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7673/2048) (7859/1048576) (by norm_num) hx24
  have hc24 : (-8267709037/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1022777841/1250000000) := cos_encl2 _ (7673/2048) (isub (-8267709037/10000000000) (-1022777841/1250000000) (imul_py (-514067587/625000000) (-8224850373/10000000000) pt157.1 hd24.1 (by norm_num)) (imul_nx (-8525529/2000000000) (8525529/2000000000) pt157.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-229967191/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2812863633/5000000000) := sin_encl2 _ (7673/2048) (iadd (-229967191/400000000) (-2812863633/5000000000) (imul_py (-2843766697/5000000000) (-5687373647/10000000000) pt157.2 hd24.1 (by norm_num)) (imul_nx (-61646381/10000000000) (61646381/10000000000) pt157.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-321176723/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1569669259/10000000000) := imul_px (-321176723/2000000000) (-1569669259/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-223339103/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-539616889/5000000000) := imul_px (-223339103/2000000000) (-539616889/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14585587373/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28358280773/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (25216332527/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (13035462327/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (496397/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (498419/131072) := imul_nn (496397/131072) (498419/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1943/512) (1011/131072) (by norm_num) hx25
  have hc25 : (-499220627/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7893525571/10000000000) := cos_encl2 _ (1943/512) (isub (-499220627/625000000) (-7893525571/10000000000) (imul_py (-794064591/1000000000) (-7940409693/10000000000) pt158.1 hd25.1 (by norm_num)) (imul_nx (-23442061/5000000000) (23442061/5000000000) pt158.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-613958259/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3008452159/5000000000) := sin_encl2 _ (1943/512) (iadd (-613958259/1000000000) (-3008452159/5000000000) (imul_py (-6078333863/10000000000) (-1215630609/2000000000) pt158.2 hd25.1 (by norm_num)) (imul_nx (-61248727/10000000000) (61248727/10000000000) pt158.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1519147999/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1482508473/10000000000) := imul_px (-1519147999/10000000000) (-1482508473/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1167686953/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-282513547/2500000000) := imul_px (-1167686953/10000000000) (-282513547/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-6138064549/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-14920394623/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (12024322787/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (12470435233/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (2009603/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2017789/524288) := imul_nn (2009603/524288) (2017789/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3933/1024) (4093/524288) (by norm_num) hx26
  have hc26 : (-120369401/156250000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7602915413/10000000000) := cos_encl2 _ (3933/1024) (isub (-120369401/156250000) (-7602915413/10000000000) (imul_py (-153067903/200000000) (-7653161927/10000000000) pt159.1 hd26.1 (by norm_num)) (imul_nx (-25123257/5000000000) (25123257/5000000000) pt159.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6496016119/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-797040409/1250000000) := sin_encl2 _ (3933/1024) (iadd (-6496016119/10000000000) (-797040409/1250000000) (imul_py (-3218133881/5000000000) (-6436071629/10000000000) pt159.2 hd26.1 (by norm_num)) (imul_nx (-59748357/10000000000) (59748357/10000000000) pt159.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-358955601/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1399126429/10000000000) := imul_px (-358955601/2500000000) (-1399126429/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-242148477/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1173402823/10000000000) := imul_px (-242148477/2000000000) (-1173402823/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32126145149/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1249596627/400000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (22837903189/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (23767467643/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1016411/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1020581/262144) := imul_nn (1016411/262144) (1020581/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7957/2048) (2085/262144) (by norm_num) hx27
  have hc27 : (-7413793907/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7305870823/10000000000) := cos_encl2 _ (7957/2048) (isub (-7413793907/10000000000) (-7305870823/10000000000) (imul_py (-1839987191/2500000000) (-3679857983/5000000000) pt160.1 hd27.1 (by norm_num)) (imul_nx (-53845143/10000000000) (53845143/10000000000) pt160.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3414204737/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3355559259/5000000000) := sin_encl2 _ (7957/2048) (iadd (-3414204737/5000000000) (-3355559259/5000000000) (imul_py (-6769871063/10000000000) (-6769656929/10000000000) pt160.2 hd27.1 (by norm_num)) (imul_nx (-58538411/10000000000) (58538411/10000000000) pt160.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-169396293/1250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1318358051/10000000000) := imul_px (-169396293/1250000000) (-1318358051/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-124816769/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-605516943/5000000000) := imul_px (-124816769/1000000000) (-605516943/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33481315493/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16279136863/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (21589735499/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (22556433757/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (2055355/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2063685/524288) := imul_nn (2055355/524288) (2063685/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8045/2048) (4165/524288) (by norm_num) hx28
  have hc28 : (-1423718901/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7005886707/10000000000) := cos_encl2 _ (8045/2048) (isub (-1423718901/2000000000) (-7005886707/10000000000) (imul_py (-7062352031/10000000000) (-7062129181/10000000000) pt161.1 hd28.1 (by norm_num)) (imul_nx (-28121237/5000000000) (28121237/5000000000) pt161.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1427175389/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7023445383/10000000000) := sin_encl2 _ (8045/2048) (iadd (-1427175389/2000000000) (-7023445383/10000000000) (imul_py (-110621451/156250000) (-884943683/1250000000) pt161.2 hd28.1 (by norm_num)) (imul_nx (-56104081/10000000000) (56104081/10000000000) pt161.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-638518929/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1240563411/10000000000) := imul_px (-638518929/5000000000) (-1240563411/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-320034559/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-310918151/2500000000) := imul_px (-320034559/2500000000) (-310918151/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (-34758353351/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-33798837137/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (20309597263/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (21312761153/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (1038571/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1042709/262144) := imul_nn (1038571/262144) (1042709/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4065/1024) (2069/262144) (by norm_num) hx29
  have hc29 : (-136413177/200000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6704163147/10000000000) := cos_encl2 _ (4065/1024) (isub (-136413177/200000000) (-6704163147/10000000000) (imul_py (-3381258157/5000000000) (-6762305683/10000000000) pt162.1 hd29.1 (by norm_num)) (imul_nx (-7267817/1250000000) (7267817/1250000000) pt162.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7420080969/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7313103729/10000000000) := sin_encl2 _ (4065/1024) (iadd (-7420080969/10000000000) (-7313103729/10000000000) (imul_py (-3683353537/5000000000) (-920809703/1250000000) pt162.2 hd29.1 (by norm_num)) (imul_nx (-10674779/2000000000) (10674779/2000000000) pt162.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-300412269/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1165688991/10000000000) := imul_px (-300412269/2500000000) (-1165688991/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1307253981/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1271568773/10000000000) := imul_px (-1307253981/10000000000) (-1271568773/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-35960002427/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-2185282883/625000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (9501171641/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1002059619/500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (1049027/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1053245/262144) := imul_nn (1049027/262144) (1053245/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (2053/512) (2109/262144) (by norm_num) hx30
  have hc30 : (-1630904023/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3200306597/5000000000) := cos_encl2 _ (2053/512) (isub (-1630904023/2500000000) (-3200306597/5000000000) (imul_py (-6462219211/10000000000) (-258480403/400000000) pt163.1 hd30.1 (by norm_num)) (imul_nx (-61396881/10000000000) (61396881/10000000000) pt163.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7683485279/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1515851731/2000000000) := sin_encl2 _ (2053/512) (iadd (-7683485279/10000000000) (-1515851731/2000000000) (imul_py (-1526299091/2000000000) (-7631248479/10000000000) pt163.2 hd30.1 (by norm_num)) (imul_nx (-812341/156250000) (812341/156250000) pt163.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-564700417/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1093479391/10000000000) := imul_px (-564700417/5000000000) (-1093479391/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1330203151/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-129483893/1000000000) := imul_px (-1330203151/10000000000) (-129483893/1000000000) hp30 hs30 (by norm_num)
  have hS30 : (-37089403261/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-36058005519/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (17672140131/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (374927069/200000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (713965/4194304) := rpow_mid 31 (by norm_num) rp165 rp166 h1 h2
  have hx31 : (4236543/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4253441/1048576) := imul_nn (4236543/1048576) (4253441/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8291/2048) (8449/1048576) (by norm_num) hx31
  have hc31 : (-6226559847/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3049726077/5000000000) := cos_encl2 _ (8291/2048) (isub (-6226559847/10000000000) (-3049726077/5000000000) (imul_py (-1540776509/2500000000) (-1232581193/2000000000) pt164.1 hd31.1 (by norm_num)) (imul_nx (-63453811/10000000000) (63453811/10000000000) pt164.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1981172873/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-782511623/1000000000) := sin_encl2 _ (8291/2048) (iadd (-1981172873/2500000000) (-782511623/1000000000) (imul_py (-7875031683/10000000000) (-7874776039/10000000000) pt164.2 hd31.1 (by norm_num)) (imul_nx (-49659809/10000000000) (49659809/10000000000) pt164.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-529950357/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1024427919/10000000000) := imul_px (-529950357/5000000000) (-1024427919/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1348960963/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-657130127/5000000000) := imul_px (-1348960963/10000000000) (-657130127/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1525972159/400000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-18541216719/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (510099349/312500000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (4358023299/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (445423761/250000000) (18478569113/10000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (19205240489/10000000000) (2573957511/1250000000) hT hI31 (by norm_num)
  have e3 := icmul (-16428461067/5000000000) (-31757265489/10000000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (833053759/2000000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (57132529/78125000) := iadd (833053759/2000000000) (57132529/78125000) (iadd (37022190929/10000000000) (39070229201/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-45063865321/10000000000) (-43629800591/10000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-4221835071/5000000000) (-784277749/1000000000) hM hI31 (by norm_num)
  have f3 := icmul (-41817789853/10000000000) (-20371033937/5000000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (3520980043/10000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (1657914851/2500000000) := isub (3520980043/10000000000) (1657914851/2500000000) (isub (-37221087831/10000000000) (-35186130449/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (833053759/2000000000)^2 ≤ PRe 31 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3520980043/10000000000)^2 ≤ PIm 31 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 31 σ t (33/64) (133/256) (189/160) (713965/4194304) (833053759/2000000000) (3520980043/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨27, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp87 rp88 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt135.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt135.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4750185689/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1195480281/2500000000) := imul_nn (4750185689/10000000000) (1195480281/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2532703253/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1019365731/2000000000) := imul_nn (2532703253/5000000000) (1019365731/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14750185689/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3695480281/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2532703253/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1019365731/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt136.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (151741591/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (194319087/1250000000) := imul_nn (151741591/1000000000) (194319087/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (5409642117/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1360398743/2500000000) := imul_nn (5409642117/10000000000) (1360398743/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16267601599/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (816823691/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10475048623/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10538423627/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp91 rp92 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt137.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-32466571/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-291189211/10000000000) := imul_px (-32466571/1000000000) (-291189211/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4829369371/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (607206101/1250000000) := imul_nn (4829369371/10000000000) (607206101/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (15942935889/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16045284609/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7652208997/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3079214487/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp93 rp94 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt138.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-17580841/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-683090077/5000000000) := imul_px (-17580841/125000000) (-683090077/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (25459257/62500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4109930859/10000000000) := imul_nn (25459257/62500000) (4109930859/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14536468609/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2935820891/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9688949557/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9753001647/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp95 rp96 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt139.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt139.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt139.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt139.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2046093599/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-400709683/2000000000) := imul_px (-2046093599/10000000000) (-400709683/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (418251377/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1693329559/5000000000) := imul_nn (418251377/1250000000) (1693329559/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1249037501/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (316888901/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2272391013/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5723165603/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp97 rp98 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2420617317/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-237701817/1000000000) := imul_px (-2420617317/10000000000) (-237701817/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1348095889/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1369622767/5000000000) := imul_nn (1348095889/5000000000) (1369622767/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (10069757693/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1029853787/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6355025477/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12815953973/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt141.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt141.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt141.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt141.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2629337187/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-323288407/1250000000) := imul_px (-2629337187/10000000000) (-323288407/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1065040219/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2174021623/10000000000) := imul_nn (1065040219/5000000000) (2174021623/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3720210253/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3856115307/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13775091173/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27805929569/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp101 rp102 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt142.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt142.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt142.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt142.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-341112699/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1344213679/5000000000) := imul_px (-341112699/1250000000) (-1344213679/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (328859839/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1686571613/10000000000) := imul_nn (328859839/2000000000) (1686571613/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2355759457/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (627975407/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29194481541/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14746250591/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt143.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt143.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt143.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt143.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-172403209/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-339983597/1250000000) := imul_px (-172403209/625000000) (-339983597/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (306564551/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (317006867/2500000000) := imul_nn (306564551/2500000000) (317006867/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (195306757/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (28799181/125000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6084147949/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (615210573/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt144.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt144.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt144.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt144.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-548174231/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2704932287/10000000000) := imul_px (-548174231/2000000000) (-2704932287/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (86701811/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (907220749/10000000000) := imul_nn (86701811/1000000000) (907220749/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-157560717/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-400997807/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6257551571/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31667749399/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp107 rp108 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt145.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt145.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt145.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt145.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-336496967/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-66475043/250000000) := imul_px (-336496967/1250000000) (-66475043/250000000) hp12 hc12 (by norm_num)
  have hi12 : (556707939/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (594623987/10000000000) := imul_nn (556707939/10000000000) (594623987/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3479779321/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3059999527/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15922232897/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16131186693/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt146.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2621631233/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-323962767/1250000000) := imul_px (-2621631233/10000000000) (-323962767/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (290766197/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (81418621/2500000000) := imul_nn (290766197/10000000000) (81418621/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-3050705277/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5651701663/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32135231991/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3258804787/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp111 rp112 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt147.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt147.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt147.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt147.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2537669103/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-502126071/2000000000) := imul_px (-2537669103/10000000000) (-502126071/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (12033881/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (18565157/2000000000) := imul_nn (12033881/2000000000) (18565157/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8639079657/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4081166009/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8048850349/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6536174731/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp113 rp114 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt148.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt148.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt148.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt148.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1223312007/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-604806329/2500000000) := imul_px (-1223312007/5000000000) (-604806329/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-28046671/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-53641781/5000000000) := imul_px (-28046671/2000000000) (-53641781/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11085703671/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5290778667/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32055168041/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32573590093/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt149.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt149.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt149.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt149.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2351128747/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-29023177/125000000) := imul_px (-2351128747/10000000000) (-29023177/125000000) hp16 hc16 (by norm_num)
  have hi16 : (-157645879/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-56274327/2000000000) := imul_px (-157645879/5000000000) (-56274327/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6718416209/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6451705747/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31739876283/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16146109229/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp117 rp118 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt150.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt150.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt150.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt150.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1126370301/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-277715621/1250000000) := imul_px (-1126370301/5000000000) (-277715621/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (-29284159/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-108191273/2500000000) := imul_px (-29284159/625000000) (-108191273/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-784478651/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7562568231/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31271329739/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (15929726683/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp119 rp120 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt151.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt151.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt151.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt151.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-86133629/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-530246393/2500000000) := imul_px (-86133629/400000000) (-530246393/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-7511571/125000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-282180001/5000000000) := imul_px (-7511571/125000000) (-282180001/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3568582749/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8623061017/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30670404059/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7823773341/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp121 rp122 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt152.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt152.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt152.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt152.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1027107713/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2021070641/10000000000) := imul_px (-1027107713/5000000000) (-2021070641/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-178808671/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-135793743/2000000000) := imul_px (-178808671/2500000000) (-135793743/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19897129171/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-770687707/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (47928271/16000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30616124649/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp123 rp124 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt153.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt153.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt153.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt153.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-489044981/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-480539369/2500000000) := imul_px (-489044981/2500000000) (-480539369/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-815892467/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-194777703/2500000000) := imul_px (-815892467/10000000000) (-194777703/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-4370661819/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21189350151/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7284819227/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29837013837/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp125 rp126 h1 h2
  have hx21 : (3756073/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3771351/1048576) := imul_nn (3756073/1048576) (3771351/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7351/2048) (7639/1048576) (by norm_num) hx21
  have hc21 : (-9045720383/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8982399341/10000000000) := cos_encl2 _ (7351/2048) (isub (-9045720383/10000000000) (-8982399341/10000000000) (imul_py (-1802835893/2000000000) (-9013940259/10000000000) pt154.1 hd21.1 (by norm_num)) (imul_nx (-15770459/5000000000) (15770459/5000000000) pt154.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-439516917/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4263715553/10000000000) := sin_encl2 _ (7351/2048) (iadd (-439516917/1000000000) (-4263715553/10000000000) (imul_py (-4329499807/10000000000) (-1082346229/2500000000) pt154.2 hd21.1 (by norm_num)) (imul_nx (-65669363/10000000000) (65669363/10000000000) pt154.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-929992089/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-456281487/2500000000) := imul_px (-929992089/5000000000) (-456281487/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-903736217/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-866340673/10000000000) := imul_px (-903736217/10000000000) (-866340673/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23713293273/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23014476099/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (28235540691/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7242668291/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp127 rp128 h1 h2
  have hx22 : (953363/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (957165/262144) := imul_nn (953363/262144) (957165/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7463/2048) (1901/262144) (by norm_num) hx22
  have hc22 : (-4399487187/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4364449441/5000000000) := cos_encl2 _ (7463/2048) (isub (-4399487187/5000000000) (-4364449441/5000000000) (imul_py (-8764051849/10000000000) (-8763821407/10000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-1396901/400000000) (1396901/400000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1219824783/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-148501977/312500000) := sin_encl2 _ (7463/2048) (iadd (-1219824783/2500000000) (-148501977/312500000) (imul_py (-4815744511/10000000000) (-963123577/2000000000) pt155.2 hd22.1 (by norm_num)) (imul_nx (-63554621/10000000000) (63554621/10000000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-883022641/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-108184443/625000000) := imul_px (-883022641/5000000000) (-108184443/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-979325867/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-942339829/10000000000) := imul_px (-979325867/10000000000) (-942339829/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-5095867711/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24745427187/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (3407026853/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5605666667/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp129 rp130 h1 h2
  have hx23 : (3867961/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3883719/1048576) := imul_nn (3867961/1048576) (3883719/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3785/1024) (7879/1048576) (by norm_num) hx23
  have hc23 : (-4270089447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-423039433/500000000) := cos_encl2 _ (3785/1024) (isub (-4270089447/5000000000) (-423039433/500000000) (imul_py (-2125150941/2500000000) (-850036379/1000000000) pt156.1 hd23.1 (by norm_num)) (imul_nx (-3957513/1000000000) (3957513/1000000000) pt156.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-213229043/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1300707579/2500000000) := sin_encl2 _ (3785/1024) (iadd (-213229043/400000000) (-1300707579/2500000000) (imul_py (-2633426269/5000000000) (-5266703853/10000000000) pt156.2 hd23.1 (by norm_num)) (imul_nx (-63873537/10000000000) (63873537/10000000000) pt156.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-334994067/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1639196811/10000000000) := imul_px (-334994067/2000000000) (-1639196811/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-261376493/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1007998569/10000000000) := imul_px (-261376493/2500000000) (-1007998569/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-2715430889/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13192311999/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6552677213/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (13510167383/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp131 rp132 h1 h2
  have hx24 : (3920717/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3936435/1048576) := imul_nn (3920717/1048576) (3936435/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7673/2048) (7859/1048576) (by norm_num) hx24
  have hc24 : (-8267709037/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1022777841/1250000000) := cos_encl2 _ (7673/2048) (isub (-8267709037/10000000000) (-1022777841/1250000000) (imul_py (-514067587/625000000) (-8224850373/10000000000) pt157.1 hd24.1 (by norm_num)) (imul_nx (-8525529/2000000000) (8525529/2000000000) pt157.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-229967191/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2812863633/5000000000) := sin_encl2 _ (7673/2048) (iadd (-229967191/400000000) (-2812863633/5000000000) (imul_py (-2843766697/5000000000) (-5687373647/10000000000) pt157.2 hd24.1 (by norm_num)) (imul_nx (-61646381/10000000000) (61646381/10000000000) pt157.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1586071331/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1550303241/10000000000) := imul_px (-1586071331/10000000000) (-1550303241/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-34466203/312500000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1065918577/10000000000) := imul_px (-34466203/312500000) (-1065918577/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28740380221/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-27934927239/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (6276947589/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (25954416189/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp133 rp134 h1 h2
  have hx25 : (496397/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (498419/131072) := imul_nn (496397/131072) (498419/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1943/512) (1011/131072) (by norm_num) hx25
  have hc25 : (-499220627/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7893525571/10000000000) := cos_encl2 _ (1943/512) (isub (-499220627/625000000) (-7893525571/10000000000) (imul_py (-794064591/1000000000) (-7940409693/10000000000) pt158.1 hd25.1 (by norm_num)) (imul_nx (-23442061/5000000000) (23442061/5000000000) pt158.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-613958259/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3008452159/5000000000) := sin_encl2 _ (1943/512) (iadd (-613958259/1000000000) (-3008452159/5000000000) (imul_py (-6078333863/10000000000) (-1215630609/2000000000) pt158.2 hd25.1 (by norm_num)) (imul_nx (-61248727/10000000000) (61248727/10000000000) pt158.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-300033227/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-146398431/1000000000) := imul_px (-300033227/2000000000) (-146398431/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1153096621/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-557966997/5000000000) := imul_px (-1153096621/10000000000) (-557966997/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-7560136589/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29398911549/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (4790938747/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (4967696439/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp167 rp168 h1 h2
  have hx26 : (2009603/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2017789/524288) := imul_nn (2009603/524288) (2017789/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3933/1024) (4093/524288) (by norm_num) hx26
  have hc26 : (-120369401/156250000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7602915413/10000000000) := cos_encl2 _ (3933/1024) (isub (-120369401/156250000) (-7602915413/10000000000) (imul_py (-153067903/200000000) (-7653161927/10000000000) pt159.1 hd26.1 (by norm_num)) (imul_nx (-25123257/5000000000) (25123257/5000000000) pt159.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6496016119/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-797040409/1250000000) := sin_encl2 _ (3933/1024) (iadd (-6496016119/10000000000) (-797040409/1250000000) (imul_py (-3218133881/5000000000) (-6436071629/10000000000) pt159.2 hd26.1 (by norm_num)) (imul_nx (-59748357/10000000000) (59748357/10000000000) pt159.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-708832437/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1381432443/10000000000) := imul_px (-708832437/5000000000) (-1381432443/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-239086247/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-14482043/125000000) := imul_px (-239086247/2000000000) (-14482043/125000000) hp26 hs26 (by norm_num)
  have hS26 : (-3165821123/1000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-3847542999/1250000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1820741/800000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (4735983751/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp169 rp170 h1 h2
  have hx27 : (1016411/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1020581/262144) := imul_nn (1016411/262144) (1020581/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7957/2048) (2085/262144) (by norm_num) hx27
  have hc27 : (-7413793907/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7305870823/10000000000) := cos_encl2 _ (7957/2048) (isub (-7413793907/10000000000) (-7305870823/10000000000) (imul_py (-1839987191/2500000000) (-3679857983/5000000000) pt160.1 hd27.1 (by norm_num)) (imul_nx (-53845143/10000000000) (53845143/10000000000) pt160.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3414204737/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3355559259/5000000000) := sin_encl2 _ (7957/2048) (iadd (-3414204737/5000000000) (-3355559259/5000000000) (imul_py (-6769871063/10000000000) (-6769656929/10000000000) pt160.2 hd27.1 (by norm_num)) (imul_nx (-58538411/10000000000) (58538411/10000000000) pt160.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-83614699/625000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1301493843/10000000000) := imul_px (-83614699/625000000) (-1301493843/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-616100647/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-23910851/200000000) := imul_px (-616100647/5000000000) (-23910851/200000000) hp27 hs27 (by norm_num)
  have hS27 : (-16498023207/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-6416367567/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (10763530603/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4496875241/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_nx (15289000843/10000000000) (1981696147/1250000000) hM hS27 (by norm_num)
  have e2 := imul_nn (506558659/200000000) (26559669393/10000000000) hT hI27 (by norm_num)
  have e3 := icmul (-2257596873/625000000) (-35140333761/10000000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (179815353/400000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (909113101/1250000000) := iadd (179815353/400000000) (909113101/1250000000) (iadd (40616933793/10000000000) (42413238569/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-38976579827/10000000000) (-37746287327/10000000000) hT hS27 (by norm_num)
  have f2 := imul_py (-1080304013/1000000000) (-2051798021/2000000000) hM hI27 (by norm_num)
  have f3 := icmul (-16634717469/5000000000) (-645592977/200000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (445257391/1250000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (6326187741/10000000000) := isub (445257391/1250000000) (6326187741/10000000000) (isub (-14358794861/5000000000) (-26943247197/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (179815353/400000000)^2 ≤ PRe 27 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (445257391/1250000000)^2 ≤ PIm 27 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 27 σ t (133/256) (67/128) (189/160) (3027485/16777216) (179815353/400000000) (445257391/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨22, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp171 rp172 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (951098643/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1196355743/2500000000) := imul_nn (951098643/2000000000) (1196355743/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (1007245971/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5065975229/10000000000) := imul_nn (1007245971/2000000000) (5065975229/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2951098643/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3696355743/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1007245971/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5065975229/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp173 rp174 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1538378393/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (786576097/5000000000) := imul_nn (1538378393/10000000000) (786576097/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5379216997/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5410490683/10000000000) := imul_nn (5379216997/10000000000) (5410490683/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2036733951/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8179287583/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2603861713/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1309558239/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp175 rp176 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-73162901/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-258709799/10000000000) := imul_px (-73162901/2500000000) (-258709799/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (480520573/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4833188759/10000000000) := imul_nn (480520573/1000000000) (4833188759/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4000305001/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16099865367/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7610326291/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15309654671/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp177 rp178 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-683097823/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-331365523/2500000000) := imul_px (-683097823/5000000000) (-331365523/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2029271453/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4094857287/10000000000) := imul_nn (2029271453/5000000000) (4094857287/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7317512179/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (590976131/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (602474859/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9702255979/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp179 rp180 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-40084579/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1961535819/10000000000) := imul_px (-40084579/200000000) (-1961535819/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1669579659/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3379701201/10000000000) := imul_nn (1669579659/5000000000) (3379701201/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (789424713/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (100100527/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11309177403/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22784213159/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp181 rp182 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2378856471/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-583714509/2500000000) := imul_px (-2378856471/10000000000) (-583714509/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2696314669/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2739600663/10000000000) := imul_nn (2696314669/10000000000) (2739600663/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10251938937/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (523900471/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1012586779/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12761906911/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp183 rp184 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2587101177/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2544413107/10000000000) := imul_px (-2587101177/10000000000) (-2544413107/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2138056557/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1090770777/5000000000) := imul_nn (2138056557/10000000000) (1090770777/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (11976309/15625000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7933596313/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1715795377/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1731584711/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp185 rp186 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-67216361/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2648235093/10000000000) := imul_px (-67216361/250000000) (-2648235093/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (828771851/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1699759451/10000000000) := imul_nn (828771851/5000000000) (1699759451/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (124404583/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (264268061/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14555134867/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29405114827/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp187 rp188 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-340044673/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2682045339/10000000000) := imul_px (-340044673/1250000000) (-2682045339/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (622223339/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (257136217/2000000000) := imul_nn (622223339/5000000000) (257136217/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (140989121/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2603315881/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7588679103/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3836349489/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp189 rp190 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-169087561/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2669555079/10000000000) := imul_px (-169087561/625000000) (-2669555079/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (444557573/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (464528921/5000000000) := imul_nn (444557573/5000000000) (464528921/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-702461/15625000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-33119599/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15621915779/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15809926877/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp191 rp192 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1329611297/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-164146591/625000000) := imul_px (-1329611297/5000000000) (-164146591/625000000) hp12 hc12 (by norm_num)
  have hi12 : (291208579/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (619812343/10000000000) := imul_nn (291208579/5000000000) (619812343/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1554398817/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1346292327/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7956562179/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32239666097/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp193 rp194 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1295876847/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-512355113/2000000000) := imul_px (-1295876847/5000000000) (-512355113/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (6384093/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (354047963/10000000000) := imul_nn (6384093/200000000) (354047963/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-178142229/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5254360219/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16072726683/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1629685703/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp195 rp196 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-78458893/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2483518331/10000000000) := imul_px (-78458893/312500000) (-2483518331/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (90927343/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (30979739/2500000000) := imul_nn (90927343/10000000000) (30979739/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-128300561/156250000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-154757571/200000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32236380709/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4089704127/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp197 rp198 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1211023133/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1197659417/5000000000) := imul_px (-1211023133/5000000000) (-1197659417/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-21607237/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-75734901/10000000000) := imul_px (-21607237/2000000000) (-75734901/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1063328217/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1266649673/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8032086131/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6528379623/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp199 rp200 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1164615833/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2300528673/10000000000) := imul_px (-1164615833/5000000000) (-2300528673/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-282780007/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-124364337/5000000000) := imul_px (-282780007/10000000000) (-124364337/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-3240628459/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12433726057/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31845564517/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32393169441/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp201 rp202 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1116809101/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2203369757/10000000000) := imul_px (-1116809101/5000000000) (-2203369757/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-432777659/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-398030519/10000000000) := imul_px (-432777659/10000000000) (-398030519/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7598066019/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7318547907/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15706393429/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (15997569461/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp203 rp204 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-42732281/200000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-421015621/2000000000) := imul_px (-42732281/200000000) (-421015621/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-564863393/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-132362631/2500000000) := imul_px (-564863393/10000000000) (-132362631/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-2166593261/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16742173919/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (6169584693/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15732844199/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp205 rp206 h1 h2
  have hx19 : (1809063/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1816409/524288) := imul_nn (1809063/524288) (1816409/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7081/2048) (3673/524288) (by norm_num) hx19
  have hc19 : (-9526854603/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4741544157/5000000000) := cos_encl2 _ (7081/2048) (isub (-9526854603/10000000000) (-4741544157/5000000000) (imul_py (-4752544043/5000000000) (-9504854831/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-21766517/10000000000) (21766517/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-396695727/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1520155069/5000000000) := sin_encl2 _ (7081/2048) (iadd (-396695727/1250000000) (-1520155069/5000000000) (imul_py (-31069761/100000000) (-1553449927/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-16647429/2500000000) (16647429/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-101993441/500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-501818597/2500000000) := imul_px (-101993441/500000000) (-501818597/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-679516821/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-643538947/10000000000) := imul_px (-679516821/10000000000) (-643538947/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-4843153727/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18749448307/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (7542101661/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30822149451/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp207 rp208 h1 h2
  have hx20 : (3681015/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3695881/1048576) := imul_nn (3681015/1048576) (3695881/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1801/512) (7433/1048576) (by norm_num) hx20
  have hc20 : (-9327491/10000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1855039937/2000000000) := cos_encl2 _ (1801/512) (isub (-9327491/10000000) (-1855039937/2000000000) (imul_py (-9301462191/10000000000) (-4650614247/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-26028809/10000000000) (26028809/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3737828313/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3605866227/10000000000) := sin_encl2 _ (1801/512) (iadd (-3737828313/10000000000) (-3605866227/10000000000) (imul_py (-1835946699/5000000000) (-1835900571/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13186983/2000000000) (13186983/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1944272871/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-955438861/5000000000) := imul_px (-1944272871/10000000000) (-955438861/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-77913323/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-742880981/10000000000) := imul_px (-77913323/1000000000) (-742880981/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21316887779/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20660326029/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14694636707/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3007926847/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp209 rp210 h1 h2
  have hx21 : (1870315/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1878037/524288) := imul_nn (1870315/524288) (1878037/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7321/2048) (3861/524288) (by norm_num) hx21
  have hc21 : (-9107538333/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9045476551/10000000000) := cos_encl2 _ (7321/2048) (isub (-9107538333/10000000000) (-9045476551/10000000000) (imul_py (-1815326101/2000000000) (-9076384379/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-7726957/2500000000) (7726957/2500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2131919587/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2065019897/5000000000) := sin_encl2 _ (7321/2048) (iadd (-2131919587/5000000000) (-2065019897/5000000000) (imul_py (-1049249097/2500000000) (-209844129/500000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-33421393/5000000000) (33421393/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1850555547/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-181621417/1000000000) := imul_px (-1850555547/10000000000) (-181621417/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-866367063/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-207314583/2500000000) := imul_px (-866367063/10000000000) (-207314583/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-11583721663/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22476540199/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (28522906351/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (14625005069/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp211 rp212 h1 h2
  have hx22 : (3797925/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3813467/1048576) := imul_nn (3797925/1048576) (3813467/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7433/2048) (7771/1048576) (by norm_num) hx22
  have hc22 : (-2217096619/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8798675327/10000000000) := cos_encl2 _ (7433/2048) (isub (-2217096619/2500000000) (-8798675327/10000000000) (imul_py (-1766730439/2000000000) (-1104176201/1250000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34734281/10000000000) (34734281/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1188079749/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4621257839/10000000000) := sin_encl2 _ (7433/2048) (iadd (-1188079749/2500000000) (-4621257839/10000000000) (imul_py (-1171713193/2500000000) (-4686724063/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-4091639/625000000) (4091639/625000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1758614289/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-551631/3200000) := imul_px (-1758614289/10000000000) (-551631/3200000) hp22 hc22 (by norm_num)
  have hi22 : (-471195979/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-905402301/10000000000) := imul_px (-471195979/5000000000) (-905402301/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-4985211523/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12100193537/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (27580514393/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (28344607837/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (5719232101/5000000000) (11878824333/10000000000) hM hS22 (by norm_num)
  have e2 := imul_nn (4040114413/1250000000) (33349202659/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (-19344757179/5000000000) (-6067941/1600000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (1267466287/2500000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (3651697871/5000000000) := iadd (1267466287/2500000000) (3651697871/5000000000) (iadd (21879689753/5000000000) (2826751687/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-29327064663/10000000000) (-14179914301/5000000000) hT hS22 (by norm_num)
  have f2 := imul_py (-13507977173/10000000000) (-6518051253/5000000000) hM hI22 (by norm_num)
  have f3 := icmul (-5183155769/2500000000) (-9959425311/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (725577693/2000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (5880771647/10000000000) := isub (725577693/2000000000) (5880771647/10000000000) (isub (-16290962157/10000000000) (-14851851429/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1267466287/2500000000)^2 ≤ PRe 22 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (725577693/2000000000)^2 ≤ PIm 22 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 22 σ t (67/128) (135/256) (753/640) (3326947/16777216) (1267466287/2500000000) (725577693/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp213 rp214 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4742634789/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4772483353/10000000000) := imul_nn (4742634789/10000000000) (4772483353/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2511306171/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2526138503/5000000000) := imul_nn (2511306171/5000000000) (2526138503/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14742634789/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14772483353/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2511306171/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2526138503/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp215 rp216 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (765895317/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (783207773/5000000000) := imul_nn (765895317/5000000000) (783207773/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5356181709/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1346830387/2500000000) := imul_nn (5356181709/10000000000) (1346830387/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16274425423/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16338898899/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10378794051/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5219799277/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp217 rp218 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-145535559/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-128656311/5000000000) := imul_px (-145535559/5000000000) (-128656311/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4779254941/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (300442923/625000000) := imul_nn (4779254941/10000000000) (300442923/625000000) hp4 hs4 (by norm_num)
  have hS4 : (3196670861/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16081586277/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (473689031/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7623342661/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp219 rp220 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-678816721/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-263431041/2000000000) := imul_px (-678816721/5000000000) (-263431041/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (2016553679/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4069194051/10000000000) := imul_nn (2016553679/5000000000) (4069194051/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14625720863/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (461388471/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (383823127/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19315879373/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp221 rp222 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-995125183/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-973927423/5000000000) := imul_px (-995125183/5000000000) (-973927423/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (165793497/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3356129323/10000000000) := imul_nn (165793497/500000000) (3356129323/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12635470497/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6408288113/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2250702629/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2834001087/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp223 rp224 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-94433717/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2317177493/10000000000) := imul_px (-94433717/400000000) (-2317177493/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1337948511/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1359427717/5000000000) := imul_nn (1337948511/5000000000) (1359427717/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2568656893/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10499398733/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1573932707/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2539086413/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp225 rp226 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-513234337/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2523829057/10000000000) := imul_px (-513234337/2000000000) (-2523829057/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2120759891/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (432778603/2000000000) := imul_nn (2120759891/10000000000) (432778603/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (7708455887/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1993892419/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27303683203/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5510951429/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp227 rp228 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1332838299/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-525120537/2000000000) := imul_px (-1332838299/5000000000) (-525120537/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1643377963/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1685232927/10000000000) := imul_nn (1643377963/10000000000) (1685232927/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5042779289/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5349966991/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14473530583/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3654998759/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp229 rp230 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2695998783/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2658029751/10000000000) := imul_px (-2695998783/10000000000) (-2658029751/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (246660729/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (25483377/200000000) := imul_nn (246660729/2000000000) (25483377/200000000) hp10 hs10 (by norm_num)
  have hS10 : (1173390253/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (67298431/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30180364811/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15257079461/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp231 rp232 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-670044667/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2644666571/10000000000) := imul_px (-670044667/2500000000) (-2644666571/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (880825843/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (460198143/5000000000) := imul_nn (880825843/10000000000) (460198143/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-166699081/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (47270669/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15530595327/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3929319401/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp233 rp234 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2633535707/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-162560959/625000000) := imul_px (-2633535707/10000000000) (-162560959/625000000) hp12 hc12 (by norm_num)
  have hi12 : (288395547/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (153456309/2500000000) := imul_nn (288395547/5000000000) (153456309/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-2966933869/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-102148187/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7909495437/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8012095111/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp235 rp236 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2565915287/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-634059221/2500000000) := imul_px (-2565915287/10000000000) (-634059221/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (316022457/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (350518293/10000000000) := imul_nn (316022457/10000000000) (350518293/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1383212289/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5089941559/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6390800841/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32398898737/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp237 rp238 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2484935389/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2458047523/10000000000) := imul_px (-2484935389/10000000000) (-2458047523/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (44997399/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (122648063/10000000000) := imul_nn (44997399/5000000000) (122648063/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1603556909/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3773994541/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32043999003/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (81303867/25000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp239 rp240 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2396560179/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2370113871/10000000000) := imul_px (-2396560179/10000000000) (-2370113871/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-106899369/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-74937973/10000000000) := imul_px (-106899369/10000000000) (-74937973/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2603586181/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9918102953/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (15968549817/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32446608827/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp241 rp242 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-46082829/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-284468373/1250000000) := imul_px (-46082829/200000000) (-284468373/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (-279733933/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-123024663/5000000000) := imul_px (-279733933/10000000000) (-123024663/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6359243087/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12193849937/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31657365701/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32200559501/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp243 rp244 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1104517499/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2179118717/10000000000) := imul_px (-1104517499/5000000000) (-2179118717/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-107003627/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-393649659/10000000000) := imul_px (-107003627/2500000000) (-393649659/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3731880293/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7186484327/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31229351193/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (15903454921/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp245 rp246 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2112626543/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1040722083/5000000000) := imul_px (-2112626543/10000000000) (-1040722083/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-27926087/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-261753163/5000000000) := imul_px (-27926087/500000000) (-261753163/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3408029543/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-822720641/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30670829453/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7820850879/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (7713006009/10000000000) (8054132319/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (7188475653/2000000000) (736137589/200000000) hT hI18 (by norm_num)
  have e3 := icmul (-19013638887/5000000000) (-9366498747/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (11256213/20000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (7395016781/10000000000) := iadd (11256213/20000000) (7395016781/10000000000) (iadd (21827692137/5000000000) (44861011769/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5012199699/2500000000) (-19282515023/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-7393148097/5000000000) (-7188475653/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (-251334783/250000000) (-2355778467/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (1875633189/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (5557172491/10000000000) := isub (1875633189/5000000000) (5557172491/10000000000) (isub (-567184749/1000000000) (-4496218829/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (11256213/20000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1875633189/5000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (135/256) (17/32) (753/640) (3653929/16777216) (11256213/20000000) (1875633189/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨23, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp171 rp172 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt135.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt135.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (148041917/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2384495603/5000000000) := imul_nn (148041917/312500000) (2384495603/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1010341963/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2541523627/5000000000) := imul_nn (1010341963/2000000000) (2541523627/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (460541917/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7384495603/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1010341963/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2541523627/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp173 rp174 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt136.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (302183587/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (309579167/2000000000) := imul_nn (302183587/2000000000) (309579167/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1346619151/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5418293129/10000000000) := imul_nn (1346619151/2500000000) (5418293129/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16248259279/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16316887041/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10438186419/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10501340383/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp175 rp176 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt137.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-161456167/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-289616621/10000000000) := imul_px (-161456167/5000000000) (-289616621/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4803287991/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2415707397/5000000000) := imul_nn (4803287991/10000000000) (2415707397/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3185069389/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (801363521/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1524147441/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15332755177/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp177 rp178 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt138.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-698826399/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-678809021/5000000000) := imul_px (-698826399/5000000000) (-678809021/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2023975917/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4084173479/10000000000) := imul_nn (2023975917/5000000000) (4084173479/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14527694147/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7334826189/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4822356561/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1213558041/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp179 rp180 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt139.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt139.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt139.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt139.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1015911317/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-994787283/5000000000) := imul_px (-1015911317/5000000000) (-994787283/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (664534819/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3363038061/10000000000) := imul_nn (664534819/2000000000) (3363038061/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12495871513/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3170019453/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22612100339/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22779966717/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp181 rp182 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-37535737/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-235901853/1000000000) := imul_px (-37535737/156250000) (-235901853/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (66894381/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (271850257/1000000000) := imul_nn (66894381/250000000) (271850257/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (2018716869/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5160529641/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25287875579/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25498469287/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp183 rp184 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt141.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt141.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt141.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt141.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-521613271/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-320673021/1250000000) := imul_px (-521613271/2000000000) (-320673021/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (2112848201/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1078217103/5000000000) := imul_nn (2112848201/10000000000) (1078217103/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (748551799/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3877837557/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1370036189/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27654903493/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp185 rp186 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt142.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt142.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt142.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt142.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2705579941/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-666362859/2500000000) := imul_px (-2705579941/10000000000) (-666362859/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (815123317/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1672157889/10000000000) := imul_nn (815123317/5000000000) (1672157889/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4779938049/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2545111839/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14515485207/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14663530691/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp187 rp188 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt143.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt143.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt143.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt143.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1366876001/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-107820581/400000000) := imul_px (-1366876001/5000000000) (-107820581/400000000) hp10 hc10 (by norm_num)
  have hi10 : (1215278041/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1256673473/10000000000) := imul_nn (1215278041/10000000000) (1256673473/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2046186047/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2394709153/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6049249691/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6116746971/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp189 rp190 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt144.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt144.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt144.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt144.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2715317911/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2679714323/10000000000) := imul_px (-2715317911/10000000000) (-2679714323/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (429467469/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (112345337/1250000000) := imul_nn (429467469/5000000000) (112345337/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (-83641483/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-28500517/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31105183393/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31482497551/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp191 rp192 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt145.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt145.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt145.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt145.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1332986087/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1316658469/5000000000) := imul_px (-1332986087/5000000000) (-1316658469/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (275665193/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (147220031/2500000000) := imul_nn (275665193/5000000000) (147220031/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1667552019/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-729580527/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31656513779/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1282855107/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp193 rp194 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt146.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2595495481/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1282932107/5000000000) := imul_px (-2595495481/10000000000) (-1282932107/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (287867409/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (322427747/10000000000) := imul_nn (287867409/10000000000) (322427747/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5930599519/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2742093161/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7986095297/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16196902711/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp195 rp196 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt147.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt147.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt147.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt147.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2511643127/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2484881693/10000000000) := imul_px (-2511643127/10000000000) (-2484881693/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (14888079/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (91873777/10000000000) := imul_nn (14888079/2500000000) (91873777/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4221121323/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1593813603/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (500061461/156250000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32485679199/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp197 rp198 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt148.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt148.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt148.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt148.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2420879267/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2393768881/10000000000) := imul_px (-2420879267/10000000000) (-2393768881/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-138757741/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-21230933/2000000000) := imul_px (-138757741/10000000000) (-21230933/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10863121913/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-323838653/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31865175763/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16189762267/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp199 rp200 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt149.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt149.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt149.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt149.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1162901337/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1148421691/5000000000) := imul_px (-1162901337/5000000000) (-1148421691/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-155947737/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-278340729/10000000000) := imul_px (-155947737/5000000000) (-278340729/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13188924587/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6329840139/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31553280289/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6420236761/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp201 rp202 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt150.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt150.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt150.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt150.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-556986497/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2197272629/10000000000) := imul_px (-556986497/2500000000) (-2197272629/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-463389523/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-53500259/1250000000) := imul_px (-463389523/10000000000) (-53500259/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (-616674823/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14856952907/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15544945383/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31673181733/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp203 rp204 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt151.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt151.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt151.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt151.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2129164899/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2097173491/10000000000) := imul_px (-2129164899/10000000000) (-2097173491/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-148544753/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-69752999/1250000000) := imul_px (-148544753/2500000000) (-69752999/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (-8773017737/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8477063199/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15247855877/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (31115157741/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp205 rp206 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt152.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt152.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt152.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt152.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1015361929/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-39959159/200000000) := imul_px (-1015361929/5000000000) (-39959159/200000000) hp19 hc19 (by norm_num)
  have hi19 : (-707055413/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-16780103/250000000) := imul_px (-707055413/10000000000) (-16780103/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-4894189833/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4738021087/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29788656341/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30443953621/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp207 rp208 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt153.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt153.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt153.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt153.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-386684407/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-75991817/400000000) := imul_px (-386684407/2000000000) (-75991817/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-806400503/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-77004677/1000000000) := imul_px (-806400503/10000000000) (-77004677/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21510181367/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20851879773/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14491127919/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29673906851/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp209 rp210 h1 h2
  have hx21 : (3756073/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3771351/1048576) := imul_nn (3756073/1048576) (3771351/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7351/2048) (7639/1048576) (by norm_num) hx21
  have hc21 : (-9045720383/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8982399341/10000000000) := cos_encl2 _ (7351/2048) (isub (-9045720383/10000000000) (-8982399341/10000000000) (imul_py (-1802835893/2000000000) (-9013940259/10000000000) pt154.1 hd21.1 (by norm_num)) (imul_nx (-15770459/5000000000) (15770459/5000000000) pt154.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-439516917/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4263715553/10000000000) := sin_encl2 _ (7351/2048) (iadd (-439516917/1000000000) (-4263715553/10000000000) (imul_py (-4329499807/10000000000) (-1082346229/2500000000) pt154.2 hd21.1 (by norm_num)) (imul_nx (-65669363/10000000000) (65669363/10000000000) pt154.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1837994793/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-901774543/5000000000) := imul_px (-1837994793/10000000000) (-901774543/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-89305193/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-6688271/78125000) := imul_px (-89305193/1000000000) (-6688271/78125000) hp21 hs21 (by norm_num)
  have hS21 : (-145926101/62500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22655428859/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (7022300977/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28817808163/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp211 rp212 h1 h2
  have hx22 : (953363/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (957165/262144) := imul_nn (953363/262144) (957165/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7463/2048) (1901/262144) (by norm_num) hx22
  have hc22 : (-4399487187/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4364449441/5000000000) := cos_encl2 _ (7463/2048) (isub (-4399487187/5000000000) (-4364449441/5000000000) (imul_py (-8764051849/10000000000) (-8763821407/10000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-1396901/400000000) (1396901/400000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1219824783/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-148501977/312500000) := sin_encl2 _ (7463/2048) (iadd (-1219824783/2500000000) (-148501977/312500000) (imul_py (-4815744511/10000000000) (-963123577/2000000000) pt155.2 hd22.1 (by norm_num)) (imul_nx (-63554621/10000000000) (63554621/10000000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-872424883/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-26721503/156250000) := imul_px (-872424883/5000000000) (-26721503/156250000) hp22 hc22 (by norm_num)
  have hi22 : (-967572309/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-465514927/5000000000) := imul_px (-967572309/10000000000) (-465514927/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-12546512963/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24365605051/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (27121631599/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (27886778309/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp247 rp248 h1 h2
  have hx23 : (3867961/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3883719/1048576) := imul_nn (3867961/1048576) (3883719/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3785/1024) (7879/1048576) (by norm_num) hx23
  have hc23 : (-4270089447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-423039433/500000000) := cos_encl2 _ (3785/1024) (isub (-4270089447/5000000000) (-423039433/500000000) (imul_py (-2125150941/2500000000) (-850036379/1000000000) pt156.1 hd23.1 (by norm_num)) (imul_nx (-3957513/1000000000) (3957513/1000000000) pt156.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-213229043/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1300707579/2500000000) := sin_encl2 _ (3785/1024) (iadd (-213229043/400000000) (-1300707579/2500000000) (imul_py (-2633426269/5000000000) (-5266703853/10000000000) pt156.2 hd23.1 (by norm_num)) (imul_nx (-63873537/10000000000) (63873537/10000000000) pt156.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-330916091/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-809621037/5000000000) := imul_px (-330916091/2000000000) (-809621037/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-516389369/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-497863857/5000000000) := imul_px (-516389369/5000000000) (-497863857/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-26747606381/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-207878777/80000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (26088852861/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (5378210119/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (6140950199/5000000000) (6373453083/5000000000) hM hS23 (by norm_num)
  have e2 := imul_nn (3836895743/1250000000) (7941263379/2500000000) hT hI23 (by norm_num)
  have e3 := icmul (-7611070093/2000000000) (-18621283851/5000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (4921715877/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (363469599/500000000) := iadd (4921715877/10000000000) (363469599/500000000) (iadd (21488533171/5000000000) (22255979841/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-15797805019/5000000000) (-6114559339/2000000000) hT hS23 (by norm_num)
  have f2 := imul_py (-128152663/100000000) (-77069121/62500000) hM hI23 (by norm_num)
  have f3 := icmul (-11876955487/5000000000) (-11450868711/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (454648343/1250000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (5996380579/10000000000) := isub (454648343/1250000000) (5996380579/10000000000) (isub (-9632275339/5000000000) (-3551506079/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4921715877/10000000000)^2 ≤ PRe 23 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (454648343/1250000000)^2 ≤ PIm 23 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 23 σ t (67/128) (135/256) (189/160) (1625215/8388608) (4921715877/10000000000) (454648343/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨20, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp213 rp214 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt135.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt135.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1181133/2500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2378048009/5000000000) := imul_nn (1181133/2500000) (2378048009/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (5038050447/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5069302869/10000000000) := imul_nn (5038050447/10000000000) (5069302869/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3681133/2500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7378048009/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5038050447/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5069302869/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp215 rp216 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt136.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (188055971/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1541267341/10000000000) := imul_nn (188055971/1250000000) (1541267341/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1340852557/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2697545291/5000000000) := imul_nn (1340852557/2500000000) (2697545291/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2028622471/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16297363359/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (416058427/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10464393451/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp217 rp218 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt137.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-160584211/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-28805253/1000000000) := imul_px (-160584211/5000000000) (-28805253/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4777347559/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (300332649/625000000) := imul_nn (4777347559/10000000000) (300332649/625000000) hp4 hs4 (by norm_num)
  have hS4 : (7953905673/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16009310829/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7589404117/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3053943167/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp219 rp220 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt138.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-694446723/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1349109629/10000000000) := imul_px (-694446723/5000000000) (-1349109629/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4022582663/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (10146443/25000000) := imul_nn (4022582663/10000000000) (10146443/25000000) hp5 hs5 (by norm_num)
  have hS5 : (145189179/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (36650503/25000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19201390897/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3865658607/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp221 rp222 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt139.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt139.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt139.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt139.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-504412899/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1975698033/10000000000) := imul_px (-504412899/2500000000) (-1975698033/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (659899939/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1669791201/5000000000) := imul_nn (659899939/2000000000) (1669791201/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (97666143/78125000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12684503167/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (703152831/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22667875437/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp223 rp224 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2384096197/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2341155033/10000000000) := imul_px (-2384096197/10000000000) (-2341155033/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1327756563/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2697917103/10000000000) := imul_nn (1327756563/5000000000) (2697917103/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10117170107/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5171674067/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12578201859/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1268289627/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp225 rp226 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt141.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt141.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt141.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt141.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-323370907/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-508926093/2000000000) := imul_px (-323370907/1250000000) (-508926093/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (523938867/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (133686799/625000000) := imul_nn (523938867/2500000000) (133686799/625000000) hp8 hs8 (by norm_num)
  have hS8 : (7530202851/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7798717669/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13626079593/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6876195331/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp227 rp228 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt142.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt142.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt142.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt142.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-53649149/200000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2642671893/10000000000) := imul_px (-53649149/200000000) (-2642671893/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1616314183/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (828933627/5000000000) := imul_nn (1616314183/10000000000) (828933627/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4847745401/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (322252861/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28868473369/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14581324289/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp229 rp230 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt143.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt143.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt143.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt143.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2709273463/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-667844583/2500000000) := imul_px (-2709273463/10000000000) (-667844583/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1204396191/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (622710489/5000000000) := imul_nn (1204396191/10000000000) (622710489/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1069235969/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (621166861/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (751821739/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7602017389/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp231 rp232 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt144.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt144.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt144.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt144.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2690003149/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2654731099/10000000000) := imul_px (-2690003149/10000000000) (-2654731099/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (850927009/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (44519179/500000000) := imul_nn (850927009/10000000000) (44519179/500000000) hp11 hs11 (by norm_num)
  have hS11 : (-551531211/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-34012731/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30923796569/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1956153321/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp233 rp234 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt145.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt145.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt145.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt145.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2640220089/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2607879483/10000000000) := imul_px (-2640220089/10000000000) (-2607879483/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (68250577/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2278093/39062500) := imul_nn (68250577/1250000000) (2278093/39062500) hp12 hs12 (by norm_num)
  have hS12 : (-31917513/100000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1388971569/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6293960237/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1992602809/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp235 rp236 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt146.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2569619771/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-635071193/2500000000) := imul_px (-2569619771/10000000000) (-635071193/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (284997621/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (159606657/5000000000) := imul_nn (284997621/10000000000) (159606657/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5761371071/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-531822791/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15877399403/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16100429129/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp237 rp238 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt147.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt147.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt147.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt147.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2485884109/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2459396903/10000000000) := imul_px (-2485884109/10000000000) (-2459396903/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (58941551/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (45465767/5000000000) := imul_nn (58941551/10000000000) (45465767/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-412362759/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7777624813/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31813740357/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1009118431/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp239 rp240 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt148.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt148.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt148.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt148.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-119770273/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-592145057/2500000000) := imul_px (-119770273/500000000) (-592145057/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-137297657/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-52518821/5000000000) := imul_px (-137297657/10000000000) (-52518821/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-66516629/62500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10146205041/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (316764427/100000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (643735043/200000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp241 rp242 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt149.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt149.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt149.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt149.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-460149879/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2272101391/10000000000) := imul_px (-460149879/2000000000) (-2272101391/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-77133943/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-55068479/2000000000) := imul_px (-77133943/2500000000) (-55068479/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2588682007/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-97018019/78125000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (1960494183/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6382281951/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp243 rp244 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt150.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt150.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt150.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt150.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-550856303/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-434617739/2000000000) := imul_px (-550856303/2500000000) (-434617739/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-229144729/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-84658267/2000000000) := imul_px (-229144729/5000000000) (-84658267/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15146835247/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14591395127/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3090961747/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1574405921/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp245 rp246 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt151.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt151.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt151.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt151.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1052630511/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1036814149/5000000000) := imul_px (-1052630511/5000000000) (-1036814149/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-146877059/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-137939749/2500000000) := imul_px (-146877059/2500000000) (-137939749/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-17252096269/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-666600937/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15161054617/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (60422577/19531250) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp249 rp250 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt152.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt152.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt152.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt152.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1003750403/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1975109687/10000000000) := imul_px (-1003750403/5000000000) (-1975109687/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-349484817/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-663528359/10000000000) := imul_px (-349484817/5000000000) (-663528359/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-770383883/400000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2330016639/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (74057849/25000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6054566213/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp251 rp252 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt153.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt153.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt153.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt153.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1910928967/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1877693353/10000000000) := imul_px (-1910928967/10000000000) (-1877693353/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-797018991/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-380544053/5000000000) := imul_px (-797018991/10000000000) (-380544053/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10585263021/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-4103565293/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (28826120609/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29511742959/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (1923546231/2000000000) (200127629/200000000) hM hS20 (by norm_num)
  have e2 := imul_nn (33915732529/10000000000) (34860746371/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (-1910928967/500000000) (-1877693353/500000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (664360543/1250000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (7313260761/10000000000) := iadd (664360543/1250000000) (7313260761/10000000000) (iadd (10883365921/2500000000) (44867127821/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1562980243/625000000) (-60351263/25000000) hT hS20 (by norm_num)
  have f2 := imul_py (-6974454879/5000000000) (-2702448807/2000000000) hM hI20 (by norm_num)
  have f3 := icmul (-797018991/500000000) (-380544053/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (3726322267/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (2874392189/5000000000) := isub (3726322267/10000000000) (2874392189/5000000000) (isub (-11495439853/10000000000) (-5095797721/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (664360543/1250000000)^2 ≤ PRe 20 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3726322267/10000000000)^2 ≤ PIm 20 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 20 σ t (135/256) (17/32) (189/160) (3456449/16777216) (664360543/1250000000) (3726322267/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (75/64) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (753/640) with g2 | g2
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
    rcases le_total t (753/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (75/64) ≤ |s.im| → |s.im| ≤ (189/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c76
end EM

#print axioms EM.RB_T120_c76.zeta_ne_zero_rect
