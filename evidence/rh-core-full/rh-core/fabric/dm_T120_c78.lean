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

namespace RB_T120_c78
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

theorem pt0 : ((6776957017/10000000000) ≤ Real.cos (423/512) ∧ Real.cos (423/512) ≤ (3388478509/5000000000)) ∧ ((919178077/1250000000) ≤ Real.sin (423/512) ∧ Real.sin (423/512) ≤ (7353424617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2587368513/10000000000) ≤ Real.cos (2681/2048) ∧ Real.cos (2681/2048) ≤ (1293684257/5000000000)) ∧ ((4829739231/5000000000) ≤ Real.sin (2681/2048) ∧ Real.sin (2681/2048) ≤ (9659478463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-407285359/5000000000) ≤ Real.cos (423/256) ∧ Real.cos (423/256) ≤ (-814570717/10000000000)) ∧ ((996676851/1000000000) ≤ Real.sin (423/256) ∧ Real.sin (423/256) ≤ (9966768511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1701201459/5000000000) ≤ Real.cos (491/256) ∧ Real.cos (491/256) ≤ (-3402402917/10000000000)) ∧ ((4701692631/5000000000) ≤ Real.sin (491/256) ∧ Real.sin (491/256) ≤ (9403385263/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-5349576151/10000000000) ≤ Real.cos (4373/2048) ∧ Real.cos (4373/2048) ≤ (-106991523/200000000)) ∧ ((8448788967/10000000000) ≤ Real.sin (4373/2048) ∧ Real.sin (4373/2048) ≤ (1056098621/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-680569483/1000000000) ≤ Real.cos (2375/1024) ∧ Real.cos (2375/1024) ≤ (-6805694829/10000000000)) ∧ ((3663417731/5000000000) ≤ Real.sin (2375/1024) ∧ Real.sin (2375/1024) ≤ (7326835463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3940509583/5000000000) ≤ Real.cos (1269/512) ∧ Real.cos (1269/512) ≤ (-1576203833/2000000000)) ∧ ((3077723871/5000000000) ≤ Real.sin (1269/512) ∧ Real.sin (1269/512) ≤ (6155447743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-9220502299/10000000000) ≤ Real.cos (1405/512) ∧ Real.cos (1405/512) ≤ (-4610251149/5000000000)) ∧ ((967675609/2500000000) ≤ Real.sin (1405/512) ∧ Real.sin (1405/512) ≤ (3870702437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4800156227/5000000000) ≤ Real.cos (5853/2048) ∧ Real.cos (5853/2048) ≤ (-9600312453/10000000000)) ∧ ((699732127/2500000000) ≤ Real.sin (5853/2048) ∧ Real.sin (5853/2048) ≤ (2798928509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9838138041/10000000000) ≤ Real.cos (6065/2048) ∧ Real.cos (6065/2048) ≤ (-245953451/250000000)) ∧ ((27999023/156250000) ≤ Real.sin (6065/2048) ∧ Real.sin (6065/2048) ≤ (1791937473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9964350579/10000000000) ≤ Real.cos (6261/2048) ∧ Real.cos (6261/2048) ≤ (-4982175289/5000000000)) ∧ ((42181677/500000000) ≤ Real.sin (6261/2048) ∧ Real.sin (6261/2048) ≤ (843633541/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9999941283/10000000000) ≤ Real.cos (6441/2048) ∧ Real.cos (6441/2048) ≤ (-4999970641/5000000000)) ∧ ((-3426871/1000000000) ≤ Real.sin (6441/2048) ∧ Real.sin (6441/2048) ≤ (-34268709/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-2490772201/2500000000) ≤ Real.cos (3305/1024) ∧ Real.cos (3305/1024) ≤ (-9963088803/10000000000)) ∧ ((-26825199/312500000) ≤ Real.sin (3305/1024) ∧ Real.sin (3305/1024) ≤ (-858406367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9868086569/10000000000) ≤ Real.cos (6767/2048) ∧ Real.cos (6767/2048) ≤ (-1233510821/1250000000)) ∧ ((-404727337/2500000000) ≤ Real.sin (6767/2048) ∧ Real.sin (6767/2048) ≤ (-1618909347/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9725440931/10000000000) ≤ Real.cos (6915/2048) ∧ Real.cos (6915/2048) ≤ (-972544093/1000000000)) ∧ ((-581796717/2500000000) ≤ Real.sin (6915/2048) ∧ Real.sin (6915/2048) ≤ (-2327186867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9543765097/10000000000) ≤ Real.cos (7055/2048) ∧ Real.cos (7055/2048) ≤ (-1192970637/1250000000)) ∧ ((-373257363/1250000000) ≤ Real.sin (7055/2048) ∧ Real.sin (7055/2048) ≤ (-2986058903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9331620977/10000000000) ≤ Real.cos (7187/2048) ∧ Real.cos (7187/2048) ≤ (-583226311/625000000)) ∧ ((-179727919/500000000) ≤ Real.sin (7187/2048) ∧ Real.sin (7187/2048) ≤ (-3594558379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4547493317/5000000000) ≤ Real.cos (457/128) ∧ Real.cos (457/128) ≤ (-9094986633/10000000000)) ∧ ((-2078534227/5000000000) ≤ Real.sin (457/128) ∧ Real.sin (457/128) ≤ (-4157068453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-8838224987/10000000000) ≤ Real.cos (7431/2048) ∧ Real.cos (7431/2048) ≤ (-4419112493/5000000000)) ∧ ((-187128957/400000000) ≤ Real.sin (7431/2048) ∧ Real.sin (7431/2048) ≤ (-1169555981/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-1712852293/2000000000) ≤ Real.cos (7545/2048) ∧ Real.cos (7545/2048) ≤ (-1070532683/1250000000)) ∧ ((-5162695573/10000000000) ≤ Real.sin (7545/2048) ∧ Real.sin (7545/2048) ≤ (-1290673893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2070057657/2500000000) ≤ Real.cos (7653/2048) ∧ Real.cos (7653/2048) ≤ (-8280230627/10000000000)) ∧ ((-5606940409/10000000000) ≤ Real.sin (7653/2048) ∧ Real.sin (7653/2048) ≤ (-700867551/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-319398063/400000000) ≤ Real.cos (7757/2048) ∧ Real.cos (7757/2048) ≤ (-3992475787/5000000000)) ∧ ((-3010006161/5000000000) ≤ Real.sin (7757/2048) ∧ Real.sin (7757/2048) ≤ (-6020012321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-3840802769/5000000000) ≤ Real.cos (7857/2048) ∧ Real.cos (7857/2048) ≤ (-7681605537/10000000000)) ∧ ((-6402572637/10000000000) ≤ Real.sin (7857/2048) ∧ Real.sin (7857/2048) ≤ (-1600643159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-7376454819/10000000000) ≤ Real.cos (497/128) ∧ Real.cos (497/128) ≤ (-3688227409/5000000000)) ∧ ((-168797057/250000000) ≤ Real.sin (497/128) ∧ Real.sin (497/128) ≤ (-6751882279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-7065808109/10000000000) ≤ Real.cos (2011/512) ∧ Real.cos (2011/512) ≤ (-1766452027/2500000000)) ∧ ((-3538161803/5000000000) ≤ Real.sin (2011/512) ∧ Real.sin (2011/512) ≤ (-1415264721/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1687929497/2500000000) ≤ Real.cos (8133/2048) ∧ Real.cos (8133/2048) ≤ (-6751717987/10000000000)) ∧ ((-7376605197/10000000000) ≤ Real.sin (8133/2048) ∧ Real.sin (8133/2048) ≤ (-1844151299/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-6436097301/10000000000) ≤ Real.cos (8219/2048) ∧ Real.cos (8219/2048) ≤ (-64360973/100000000)) ∧ ((-3826769249/5000000000) ≤ Real.sin (8219/2048) ∧ Real.sin (8219/2048) ≤ (-7653538497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-5807222163/10000000000) ≤ Real.cos (4191/1024) ∧ Real.cos (4191/1024) ≤ (-2903611081/5000000000)) ∧ ((-8141017797/10000000000) ≤ Real.sin (4191/1024) ∧ Real.sin (4191/1024) ≤ (-2035254449/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1374276767/2500000000) ≤ Real.cos (8459/2048) ∧ Real.cos (8459/2048) ≤ (-5497107067/10000000000)) ∧ ((-65262117/78125000) ≤ Real.sin (8459/2048) ∧ Real.sin (8459/2048) ≤ (-334142039/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-2593786791/5000000000) ≤ Real.cos (4267/1024) ∧ Real.cos (4267/1024) ≤ (-5187573581/10000000000)) ∧ ((-8549215189/10000000000) ≤ Real.sin (4267/1024) ∧ Real.sin (4267/1024) ≤ (-2137303797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-4879610197/10000000000) ≤ Real.cos (8607/2048) ∧ Real.cos (8607/2048) ≤ (-1219902549/2500000000)) ∧ ((-8728654211/10000000000) ≤ Real.sin (8607/2048) ∧ Real.sin (8607/2048) ≤ (-872865421/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-4574134067/10000000000) ≤ Real.cos (4339/1024) ∧ Real.cos (4339/1024) ≤ (-2287067033/5000000000)) ∧ ((-8892541681/10000000000) ≤ Real.sin (4339/1024) ∧ Real.sin (4339/1024) ≤ (-111156771/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((6766178131/10000000000) ≤ Real.cos (1695/2048) ∧ Real.cos (1695/2048) ≤ (1691544533/2500000000)) ∧ ((3681671953/5000000000) ≤ Real.sin (1695/2048) ∧ Real.sin (1695/2048) ≤ (7363343907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((639764549/2500000000) ≤ Real.cos (2687/2048) ∧ Real.cos (2687/2048) ≤ (2559058197/10000000000)) ∧ ((9667017179/10000000000) ≤ Real.sin (2687/2048) ∧ Real.sin (2687/2048) ≤ (483350859/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-421883349/5000000000) ≤ Real.cos (1695/1024) ∧ Real.cos (1695/1024) ≤ (-843766697/10000000000)) ∧ ((9964339303/10000000000) ≤ Real.sin (1695/1024) ∧ Real.sin (1695/1024) ≤ (1245542413/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-85977721/250000000) ≤ Real.cos (123/64) ∧ Real.cos (123/64) ≤ (-3439108839/10000000000)) ∧ ((9390022917/10000000000) ≤ Real.sin (123/64) ∧ Real.sin (123/64) ≤ (4695011459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-1346663211/2500000000) ≤ Real.cos (2191/1024) ∧ Real.cos (2191/1024) ≤ (-5386652843/10000000000)) ∧ ((4212599291/5000000000) ≤ Real.sin (2191/1024) ∧ Real.sin (2191/1024) ≤ (8425198583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-3418913509/5000000000) ≤ Real.cos (4759/2048) ∧ Real.cos (4759/2048) ≤ (-6837827017/10000000000)) ∧ ((1824214243/2500000000) ≤ Real.sin (4759/2048) ∧ Real.sin (4759/2048) ≤ (7296856973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-988499161/1250000000) ≤ Real.cos (5085/2048) ∧ Real.cos (5085/2048) ≤ (-7907993287/10000000000)) ∧ ((765094379/1250000000) ≤ Real.sin (5085/2048) ∧ Real.sin (5085/2048) ≤ (6120755033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-8690244229/10000000000) ≤ Real.cos (2687/1024) ∧ Real.cos (2687/1024) ≤ (-2172561057/2500000000)) ∧ ((494769191/1000000000) ≤ Real.sin (2687/1024) ∧ Real.sin (2687/1024) ≤ (4947691911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-4620579553/5000000000) ≤ Real.cos (5631/2048) ∧ Real.cos (5631/2048) ≤ (-1848231821/2000000000)) ∧ ((191056133/500000000) ≤ Real.sin (5631/2048) ∧ Real.sin (5631/2048) ≤ (3821122661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-9615207211/10000000000) ≤ Real.cos (733/256) ∧ Real.cos (733/256) ≤ (-961520721/1000000000)) ∧ ((549464841/2000000000) ≤ Real.sin (733/256) ∧ Real.sin (733/256) ≤ (1373662103/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-2462117183/2500000000) ≤ Real.cos (6077/2048) ∧ Real.cos (6077/2048) ≤ (-9848468731/10000000000)) ∧ ((1734261701/10000000000) ≤ Real.sin (6077/2048) ∧ Real.sin (6077/2048) ≤ (867130851/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-9969122667/10000000000) ≤ Real.cos (6273/2048) ∧ Real.cos (6273/2048) ≤ (-4984561333/5000000000)) ∧ ((31409381/400000000) ≤ Real.sin (6273/2048) ∧ Real.sin (6273/2048) ≤ (392617263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-9999522297/10000000000) ≤ Real.cos (3227/1024) ∧ Real.cos (3227/1024) ≤ (-1249940287/1250000000)) ∧ ((-97743783/10000000000) ≤ Real.sin (3227/1024) ∧ Real.sin (3227/1024) ≤ (-48871891/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-9957439253/10000000000) ≤ Real.cos (6623/2048) ∧ Real.cos (6623/2048) ≤ (-2489359813/2500000000)) ∧ ((-14400483/156250000) ≤ Real.sin (6623/2048) ∧ Real.sin (6623/2048) ≤ (-921630911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-394271573/400000000) ≤ Real.cos (6781/2048) ∧ Real.cos (6781/2048) ≤ (-2464197331/2500000000)) ∧ ((-84316431/500000000) ≤ Real.sin (6781/2048) ∧ Real.sin (6781/2048) ≤ (-1686328619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-2427326329/2500000000) ≤ Real.cos (6929/2048) ∧ Real.cos (6929/2048) ≤ (-1941861063/2000000000)) ∧ ((-1196807241/5000000000) ≤ Real.sin (6929/2048) ∧ Real.sin (6929/2048) ≤ (-2393614481/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-1904625951/2000000000) ≤ Real.cos (7069/2048) ∧ Real.cos (7069/2048) ≤ (-4761564877/5000000000)) ∧ ((-381403651/1250000000) ≤ Real.sin (7069/2048) ∧ Real.sin (7069/2048) ≤ (-3051229207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-116335387/125000000) ≤ Real.cos (7201/2048) ∧ Real.cos (7201/2048) ≤ (-9306830959/10000000000)) ∧ ((-146330571/400000000) ≤ Real.sin (7201/2048) ∧ Real.sin (7201/2048) ≤ (-1829132137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-2266589223/2500000000) ≤ Real.cos (3663/1024) ∧ Real.cos (3663/1024) ≤ (-9066356891/10000000000)) ∧ ((-4219143601/10000000000) ≤ Real.sin (3663/1024) ∧ Real.sin (3663/1024) ≤ (-10547859/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-8803723899/10000000000) ≤ Real.cos (3723/1024) ∧ Real.cos (3723/1024) ≤ (-4401861949/5000000000)) ∧ ((-4742830961/10000000000) ≤ Real.sin (3723/1024) ∧ Real.sin (3723/1024) ≤ (-59285387/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-2132192443/2500000000) ≤ Real.cos (7559/2048) ∧ Real.cos (7559/2048) ≤ (-8528769771/10000000000)) ∧ ((-5221119247/10000000000) ≤ Real.sin (7559/2048) ∧ Real.sin (7559/2048) ≤ (-2610559623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-1647788489/2000000000) ≤ Real.cos (1917/512) ∧ Real.cos (1917/512) ≤ (-2059735611/2500000000)) ∧ ((-2833717849/5000000000) ≤ Real.sin (1917/512) ∧ Real.sin (1917/512) ≤ (-5667435697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-794064591/1000000000) ≤ Real.cos (1943/512) ∧ Real.cos (1943/512) ≤ (-7940645909/10000000000)) ∧ ((-6078333863/10000000000) ≤ Real.sin (1943/512) ∧ Real.sin (1943/512) ≤ (-3039166931/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-7634506079/10000000000) ≤ Real.cos (123/32) ∧ Real.cos (123/32) ≤ (-3817253039/5000000000)) ∧ ((-1614665541/2500000000) ≤ Real.sin (123/32) ∧ Real.sin (123/32) ≤ (-6458662163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-1464696233/2000000000) ≤ Real.cos (249/64) ∧ Real.cos (249/64) ≤ (-1830870291/2500000000)) ∧ ((-6809304197/10000000000) ≤ Real.sin (249/64) ∧ Real.sin (249/64) ≤ (-1702326049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-7010309263/10000000000) ≤ Real.cos (2015/512) ∧ Real.cos (2015/512) ≤ (-3505154631/5000000000)) ∧ ((-7131308719/10000000000) ≤ Real.sin (2015/512) ∧ Real.sin (2015/512) ≤ (-3565654359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-6693882801/10000000000) ≤ Real.cos (8149/2048) ∧ Real.cos (8149/2048) ≤ (-16734707/25000000)) ∧ ((-3714563671/5000000000) ≤ Real.sin (8149/2048) ∧ Real.sin (8149/2048) ≤ (-7429127341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-6376108227/10000000000) ≤ Real.cos (8235/2048) ∧ Real.cos (8235/2048) ≤ (-3188054113/5000000000)) ∧ ((-770358643/1000000000) ≤ Real.sin (8235/2048) ∧ Real.sin (8235/2048) ≤ (-7703586429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-6058752237/10000000000) ≤ Real.cos (4159/1024) ∧ Real.cos (4159/1024) ≤ (-1514688059/2500000000)) ∧ ((-7955596857/10000000000) ≤ Real.sin (4159/1024) ∧ Real.sin (4159/1024) ≤ (-994449607/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-5743443887/10000000000) ≤ Real.cos (4199/1024) ∧ Real.cos (4199/1024) ≤ (-2871721943/5000000000)) ∧ ((-1637227563/2000000000) ≤ Real.sin (4199/1024) ∧ Real.sin (4199/1024) ≤ (-4093068907/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-2713788741/5000000000) ≤ Real.cos (2119/512) ∧ Real.cos (2119/512) ≤ (-5427577481/10000000000)) ∧ ((-524930809/625000000) ≤ Real.sin (2119/512) ∧ Real.sin (2119/512) ≤ (-8398892943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-5116430513/10000000000) ≤ Real.cos (8551/2048) ∧ Real.cos (8551/2048) ≤ (-319776907/625000000)) ∧ ((-8591981077/10000000000) ≤ Real.sin (8551/2048) ∧ Real.sin (8551/2048) ≤ (-2147995269/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-4806988271/10000000000) ≤ Real.cos (539/128) ∧ Real.cos (539/128) ≤ (-480698827/1000000000)) ∧ ((-876885761/1000000000) ≤ Real.sin (539/128) ∧ Real.sin (539/128) ≤ (-8768857609/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-2250081143/5000000000) ≤ Real.cos (8695/2048) ∧ Real.cos (8695/2048) ≤ (-900032457/2000000000)) ∧ ((-2232550943/2500000000) ≤ Real.sin (8695/2048) ∧ Real.sin (8695/2048) ≤ (-8930203771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((677336567/1000000000) ≤ Real.cos (1693/2048) ∧ Real.cos (1693/2048) ≤ (6773365671/10000000000)) ∧ ((2298979/3125000) ≤ Real.sin (1693/2048) ∧ Real.sin (1693/2048) ≤ (7356732801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((643304029/2500000000) ≤ Real.cos (671/512) ∧ Real.cos (671/512) ≤ (2573216117/10000000000)) ∧ ((2415814547/2500000000) ≤ Real.sin (671/512) ∧ Real.sin (671/512) ≤ (9663258189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((-414584799/5000000000) ≤ Real.cos (3387/2048) ∧ Real.cos (3387/2048) ≤ (-829169597/10000000000)) ∧ ((9965564599/10000000000) ≤ Real.sin (3387/2048) ∧ Real.sin (3387/2048) ≤ (49827823/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((-855190601/2500000000) ≤ Real.cos (983/512) ∧ Real.cos (983/512) ≤ (-3420762403/10000000000)) ∧ ((2349180503/2500000000) ≤ Real.sin (983/512) ∧ Real.sin (983/512) ≤ (9396722013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((-2685093557/5000000000) ≤ Real.cos (2189/1024) ∧ Real.cos (2189/1024) ≤ (-5370187113/10000000000)) ∧ ((8435703311/10000000000) ≤ Real.sin (2189/1024) ∧ Real.sin (2189/1024) ≤ (527231457/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-1363998413/2000000000) ≤ Real.cos (2377/1024) ∧ Real.cos (2377/1024) ≤ (-13320297/19531250)) ∧ ((7313529123/10000000000) ≤ Real.sin (2377/1024) ∧ Real.sin (2377/1024) ≤ (1828382281/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((-1578605297/2000000000) ≤ Real.cos (635/256) ∧ Real.cos (635/256) ≤ (-1973256621/2500000000)) ∧ ((1535010849/2500000000) ≤ Real.sin (635/256) ∧ Real.sin (635/256) ≤ (6140043397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((-1735142353/2000000000) ≤ Real.cos (671/256) ∧ Real.cos (671/256) ≤ (-2168927941/2500000000)) ∧ ((248656517/500000000) ≤ Real.sin (671/256) ∧ Real.sin (671/256) ≤ (4973130341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp158 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt160 : ((-4615901331/5000000000) ≤ Real.cos (2813/1024) ∧ Real.cos (2813/1024) ≤ (-9231802661/10000000000)) ∧ ((3843672673/10000000000) ≤ Real.sin (2813/1024) ∧ Real.sin (2813/1024) ≤ (1921836337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((-2402117807/2500000000) ≤ Real.cos (5859/2048) ∧ Real.cos (5859/2048) ≤ (-9608471227/10000000000)) ∧ ((2770790621/10000000000) ≤ Real.sin (5859/2048) ∧ Real.sin (5859/2048) ≤ (1385395311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt166 : ((-9843345629/10000000000) ≤ Real.cos (6071/2048) ∧ Real.cos (6071/2048) ≤ (-2460836407/2500000000)) ∧ ((1763107153/10000000000) ≤ Real.sin (6071/2048) ∧ Real.sin (6071/2048) ≤ (881553577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp167 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt169 : ((-2491694849/2500000000) ≤ Real.cos (6267/2048) ∧ Real.cos (6267/2048) ≤ (-1993355879/2000000000)) ∧ ((101804691/1250000000) ≤ Real.sin (6267/2048) ∧ Real.sin (6267/2048) ≤ (814437529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp170 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt172 : ((-4999882871/5000000000) ≤ Real.cos (403/128) ∧ Real.cos (403/128) ≤ (-9999765741/10000000000)) ∧ ((-6844793/1000000000) ≤ Real.sin (403/128) ∧ Real.sin (403/128) ≤ (-68447929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((-2490132797/2500000000) ≤ Real.cos (827/256) ∧ Real.cos (827/256) ≤ (-9960531187/10000000000)) ∧ ((-887591379/10000000000) ≤ Real.sin (827/256) ∧ Real.sin (827/256) ≤ (-443795689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((-2465623889/2500000000) ≤ Real.cos (3387/1024) ∧ Real.cos (3387/1024) ≤ (-1972499111/2000000000)) ∧ ((-1652628637/10000000000) ≤ Real.sin (3387/1024) ∧ Real.sin (3387/1024) ≤ (-413157159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((-1943485977/2000000000) ≤ Real.cos (3461/1024) ∧ Real.cos (3461/1024) ≤ (-2429357471/2500000000)) ∧ ((-1180207231/5000000000) ≤ Real.sin (3461/1024) ∧ Real.sin (3461/1024) ≤ (-2360414461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt184 : ((-4766751557/5000000000) ≤ Real.cos (3531/1024) ∧ Real.cos (3531/1024) ≤ (-9533503113/10000000000)) ∧ ((-3018661689/10000000000) ≤ Real.sin (3531/1024) ∧ Real.sin (3531/1024) ≤ (-377332711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp185 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt187 : ((-1863856081/2000000000) ≤ Real.cos (3597/1024) ∧ Real.cos (3597/1024) ≤ (-2329820101/2500000000)) ∧ ((-362643251/1000000000) ≤ Real.sin (3597/1024) ∧ Real.sin (3597/1024) ≤ (-3626432509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp188 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt190 : ((-4540362403/5000000000) ≤ Real.cos (7319/2048) ∧ Real.cos (7319/2048) ≤ (-1816144961/2000000000)) ∧ ((-1047032623/2500000000) ≤ Real.sin (7319/2048) ∧ Real.sin (7319/2048) ≤ (-4188130491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp191 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt193 : ((-1102772921/1250000000) ≤ Real.cos (3719/1024) ∧ Real.cos (3719/1024) ≤ (-8822183367/10000000000)) ∧ ((-4708405317/10000000000) ≤ Real.sin (3719/1024) ∧ Real.sin (3719/1024) ≤ (-1177101329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp194 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt196 : ((-8546565541/10000000000) ≤ Real.cos (59/16) ∧ Real.cos (59/16) ≤ (-427328277/500000000)) ∧ ((-5191937737/10000000000) ≤ Real.sin (59/16) ∧ Real.sin (59/16) ≤ (-648992217/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp197 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt199 : ((-41291327/50000000) ≤ Real.cos (7661/2048) ∧ Real.cos (7661/2048) ≤ (-8258265399/10000000000)) ∧ ((-5639242201/10000000000) ≤ Real.sin (7661/2048) ∧ Real.sin (7661/2048) ≤ (-28196211/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp200 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt202 : ((-7961375041/10000000000) ≤ Real.cos (7765/2048) ∧ Real.cos (7765/2048) ≤ (-24879297/31250000)) ∧ ((-6051157531/10000000000) ≤ Real.sin (7765/2048) ∧ Real.sin (7765/2048) ≤ (-605115753/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp203 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt205 : ((-7659676917/10000000000) ≤ Real.cos (983/256) ∧ Real.cos (983/256) ≤ (-1914919229/2500000000)) ∧ ((-257151627/400000000) ≤ Real.sin (983/256) ∧ Real.sin (983/256) ≤ (-3214395337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp206 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt208 : ((-1837506017/2500000000) ≤ Real.cos (995/256) ∧ Real.cos (995/256) ≤ (-7350024067/10000000000)) ∧ ((-6780644971/10000000000) ≤ Real.sin (995/256) ∧ Real.sin (995/256) ≤ (-678064497/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp209 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt211 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp212 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((-3361425843/5000000000) ≤ Real.cos (8141/2048) ∧ Real.cos (8141/2048) ≤ (-1344570337/2000000000)) ∧ ((-7402922749/10000000000) ≤ Real.sin (8141/2048) ∧ Real.sin (8141/2048) ≤ (-1850730687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp215 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt217 : ((-6406151639/10000000000) ≤ Real.cos (8227/2048) ∧ Real.cos (8227/2048) ≤ (-3203075819/5000000000)) ∧ ((-7678621047/10000000000) ≤ Real.sin (8227/2048) ∧ Real.sin (8227/2048) ≤ (-3839310523/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp218 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 130 256 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((29:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3074743/16777216) :=
  rpow_hi 29 (by norm_num) (129/256) 129 256 (3074743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((-6089782483/10000000000) ≤ Real.cos (4155/1024) ∧ Real.cos (4155/1024) ≤ (-3044891241/5000000000)) ∧ ((-396593461/500000000) ≤ Real.sin (4155/1024) ∧ Real.sin (4155/1024) ≤ (-7931869219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp221 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (65/128) 130 256 (745691/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((30:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1511331/8388608) :=
  rpow_hi 30 (by norm_num) (129/256) 129 256 (1511331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt223 : ((-5775377087/10000000000) ≤ Real.cos (4195/1024) ∧ Real.cos (4195/1024) ≤ (-2887688543/5000000000)) ∧ ((-816364009/1000000000) ≤ Real.sin (4195/1024) ∧ Real.sin (4195/1024) ≤ (-8163640089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp224 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (65/128) 130 256 (2933509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((31:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2973129/16777216) :=
  rpow_hi 31 (by norm_num) (129/256) 129 256 (2973129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt226 : ((-5464434153/10000000000) ≤ Real.cos (8467/2048) ∧ Real.cos (8467/2048) ≤ (-683054269/1250000000)) ∧ ((-8374960263/10000000000) ≤ Real.sin (8467/2048) ∧ Real.sin (8467/2048) ≤ (-4187480131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp227 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (65/128) 130 256 (2886593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((32:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1462971/8388608) :=
  rpow_hi 32 (by norm_num) (129/256) 129 256 (1462971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt229 : ((-2574976909/5000000000) ≤ Real.cos (8543/2048) ∧ Real.cos (8543/2048) ≤ (-5149953817/10000000000)) ∧ ((-8571929519/10000000000) ≤ Real.sin (8543/2048) ∧ Real.sin (8543/2048) ≤ (-4285964759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp230 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (65/128) 130 256 (2841837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((33:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2880923/16777216) :=
  rpow_hi 33 (by norm_num) (129/256) 129 256 (2880923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt232 : ((-4841204859/10000000000) ≤ Real.cos (1077/256) ∧ Real.cos (1077/256) ≤ (-2420602429/5000000000)) ∧ ((-8750013459/10000000000) ≤ Real.sin (1077/256) ∧ Real.sin (1077/256) ≤ (-4375006729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp233 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (65/128) 130 256 (349885/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((34:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2837909/16777216) :=
  rpow_hi 34 (by norm_num) (129/256) 129 256 (2837909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt235 : ((-2269681383/5000000000) ≤ Real.cos (4343/1024) ∧ Real.cos (4343/1024) ≤ (-907872553/2000000000)) ∧ ((-8910341503/10000000000) ≤ Real.sin (4343/1024) ∧ Real.sin (4343/1024) ≤ (-4455170751/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp236 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (65/128) 130 256 (2758179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((35:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2796757/16777216) :=
  rpow_hi 35 (by norm_num) (129/256) 129 256 (2796757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt238 : ((-169465661/400000000) ≤ Real.cos (8755/2048) ∧ Real.cos (8755/2048) ≤ (-1059160381/2500000000)) ∧ ((-9058193451/10000000000) ≤ Real.sin (8755/2048) ∧ Real.sin (8755/2048) ≤ (-181163869/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp239 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (65/128) 130 256 (2719003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((36:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (344667/2097152) :=
  rpow_hi 36 (by norm_num) (129/256) 129 256 (344667/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt241 : ((-787618009/2000000000) ≤ Real.cos (4411/1024) ∧ Real.cos (4411/1024) ≤ (-984522511/2500000000)) ∧ ((-287247591/312500000) ≤ Real.sin (4411/1024) ∧ Real.sin (4411/1024) ≤ (-9191922911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp242 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (65/128) 130 256 (1340717/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((37:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2719529/16777216) :=
  rpow_hi 37 (by norm_num) (129/256) 129 256 (2719529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt244 : ((-3644419897/10000000000) ≤ Real.cos (8887/2048) ∧ Real.cos (8887/2048) ≤ (-455552487/1250000000)) ∧ ((-931226093/1000000000) ≤ Real.sin (8887/2048) ∧ Real.sin (8887/2048) ≤ (-9312260929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp245 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (65/128) 130 256 (2645365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((38:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2683227/16777216) :=
  rpow_hi 38 (by norm_num) (129/256) 129 256 (2683227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt247 : ((-837919937/2500000000) ≤ Real.cos (8951/2048) ∧ Real.cos (8951/2048) ≤ (-3351679747/10000000000)) ∧ ((-2355395971/2500000000) ≤ Real.sin (8951/2048) ∧ Real.sin (8951/2048) ≤ (-9421583883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp248 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (65/128) 130 256 (652675/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((39:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2648335/16777216) :=
  rpow_hi 39 (by norm_num) (129/256) 129 256 (2648335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt250 : ((-191560239/625000000) ≤ Real.cos (9013/2048) ∧ Real.cos (9013/2048) ≤ (-3064963823/10000000000)) ∧ ((-9518718231/10000000000) ≤ Real.sin (9013/2048) ∧ Real.sin (9013/2048) ≤ (-951871823/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp251 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 40 (by norm_num) (65/128) 130 256 (1288675/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((40:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2614763/16777216) :=
  rpow_hi 40 (by norm_num) (129/256) 129 256 (2614763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt253 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp254 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 41 (by norm_num) (65/128) 130 256 (1272617/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((41:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2582429/16777216) :=
  rpow_hi 41 (by norm_num) (129/256) 129 256 (2582429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt256 : ((-501402567/2000000000) ≤ Real.cos (2283/512) ∧ Real.cos (2283/512) ≤ (-1253506417/5000000000)) ∧ ((-193612899/200000000) ≤ Real.sin (2283/512) ∧ Real.sin (2283/512) ≤ (-9680644949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp257 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 42 (by norm_num) (65/128) 130 256 (2514277/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((42:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2551261/16777216) :=
  rpow_hi 42 (by norm_num) (129/256) 129 256 (2551261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt259 : ((-89465787/400000000) ≤ Real.cos (9189/2048) ∧ Real.cos (9189/2048) ≤ (-1118322337/5000000000)) ∧ ((-1218332753/1250000000) ≤ Real.sin (9189/2048) ∧ Real.sin (9189/2048) ≤ (-9746662023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp260 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 43 (by norm_num) (65/128) 130 256 (2484413/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (((43:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2521189/16777216) :=
  rpow_hi 43 (by norm_num) (129/256) 129 256 (2521189/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt262 : ((-245568009/1250000000) ≤ Real.cos (4623/1024) ∧ Real.cos (4623/1024) ≤ (-1964544071/10000000000)) ∧ ((-9805129607/10000000000) ≤ Real.sin (4623/1024) ∧ Real.sin (4623/1024) ≤ (-4902564803/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp263 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 44 (by norm_num) (65/128) 130 256 (2455577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((44:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1246075/8388608) :=
  rpow_hi 44 (by norm_num) (129/256) 129 256 (1246075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt265 : ((-1705357473/10000000000) ≤ Real.cos (2325/512) ∧ Real.cos (2325/512) ≤ (-53292421/312500000)) ∧ ((-9853514901/10000000000) ≤ Real.sin (2325/512) ∧ Real.sin (2325/512) ≤ (-98535149/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp266 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 45 (by norm_num) (65/128) 130 256 (1213857/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (((45:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (308011/2097152) :=
  rpow_hi 45 (by norm_num) (129/256) 129 256 (308011/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt268 : ((-1444985329/10000000000) ≤ Real.cos (4677/1024) ∧ Real.cos (4677/1024) ≤ (-90311583/625000000)) ∧ ((-9895050147/10000000000) ≤ Real.sin (4677/1024) ∧ Real.sin (4677/1024) ≤ (-4947525073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp269 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 46 (by norm_num) (65/128) 130 256 (4689/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((46:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (609237/4194304) :=
  rpow_hi 46 (by norm_num) (129/256) 129 256 (609237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt271 : ((-1188456997/10000000000) ≤ Real.cos (9407/2048) ∧ Real.cos (9407/2048) ≤ (-297114249/2500000000)) ∧ ((-1241140919/1250000000) ≤ Real.sin (9407/2048) ∧ Real.sin (9407/2048) ≤ (-9929127351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp272 : (593673/4194304) ≤ (((47:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 47 (by norm_num) (65/128) 130 256 (593673/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((47:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2410681/16777216) :=
  rpow_hi 47 (by norm_num) (129/256) 129 256 (2410681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt274 : ((-940855531/10000000000) ≤ Real.cos (4729/1024) ∧ Real.cos (4729/1024) ≤ (-94085553/1000000000)) ∧ ((-9955641159/10000000000) ≤ Real.sin (4729/1024) ∧ Real.sin (4729/1024) ≤ (-4977820579/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp275 : (2349439/16777216) ≤ (((48:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 48 (by norm_num) (65/128) 130 256 (2349439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((48:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1192621/8388608) :=
  rpow_hi 48 (by norm_num) (129/256) 129 256 (1192621/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt277 : ((844423091/1250000000) ≤ Real.cos (849/1024) ∧ Real.cos (849/1024) ≤ (6755384729/10000000000)) ∧ ((1843311849/2500000000) ≤ Real.sin (849/1024) ∧ Real.sin (849/1024) ≤ (7373247397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((2535449477/10000000000) ≤ Real.cos (673/512) ∧ Real.cos (673/512) ≤ (1267724739/5000000000)) ∧ ((9673236063/10000000000) ≤ Real.sin (673/512) ∧ Real.sin (673/512) ≤ (302288627/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-877819503/10000000000) ≤ Real.cos (3397/2048) ∧ Real.cos (3397/2048) ≤ (-438909751/5000000000)) ∧ ((622587321/625000000) ≤ Real.sin (3397/2048) ∧ Real.sin (3397/2048) ≤ (9961397137/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-695152457/2000000000) ≤ Real.cos (493/256) ∧ Real.cos (493/256) ≤ (-868940571/2500000000)) ∧ ((2344129323/2500000000) ≤ Real.sin (493/256) ∧ Real.sin (493/256) ≤ (9376517293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-542362551/1000000000) ≤ Real.cos (4391/2048) ∧ Real.cos (4391/2048) ≤ (-5423625509/10000000000)) ∧ ((840144549/1000000000) ≤ Real.sin (4391/2048) ∧ Real.sin (4391/2048) ≤ (8401445491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-1373965431/2000000000) ≤ Real.cos (149/64) ∧ Real.cos (149/64) ≤ (-3434913577/5000000000)) ∧ ((3633368783/5000000000) ≤ Real.sin (149/64) ∧ Real.sin (149/64) ≤ (7266737567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-3968892699/5000000000) ≤ Real.cos (5095/2048) ∧ Real.cos (5095/2048) ≤ (-7937785397/10000000000)) ∧ ((1520517243/2500000000) ≤ Real.sin (5095/2048) ∧ Real.sin (5095/2048) ≤ (6082068973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-871429919/1000000000) ≤ Real.cos (673/256) ∧ Real.cos (673/256) ≤ (-8714299189/10000000000)) ∧ ((981040053/2000000000) ≤ Real.sin (673/256) ∧ Real.sin (673/256) ≤ (2452600133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-4630774659/5000000000) ≤ Real.cos (2821/1024) ∧ Real.cos (2821/1024) ≤ (-9261549317/10000000000)) ∧ ((75428653/200000000) ≤ Real.sin (2821/1024) ∧ Real.sin (2821/1024) ≤ (3771432651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((-9631139667/10000000000) ≤ Real.cos (1469/512) ∧ Real.cos (1469/512) ≤ (-4815569833/5000000000)) ∧ ((1345469131/5000000000) ≤ Real.sin (1469/512) ∧ Real.sin (1469/512) ≤ (2690938263/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((-1232307663/1250000000) ≤ Real.cos (6089/2048) ∧ Real.cos (6089/2048) ≤ (-9858461303/10000000000)) ∧ ((1676526389/10000000000) ≤ Real.sin (6089/2048) ∧ Real.sin (6089/2048) ≤ (167652639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((-9973552493/10000000000) ≤ Real.cos (6285/2048) ∧ Real.cos (6285/2048) ≤ (-2493388123/2500000000)) ∧ ((90851069/1250000000) ≤ Real.sin (6285/2048) ∧ Real.sin (6285/2048) ≤ (726808553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((-2499675101/2500000000) ≤ Real.cos (6467/2048) ∧ Real.cos (6467/2048) ≤ (-9998700403/10000000000)) ∧ ((-80607459/5000000000) ≤ Real.sin (6467/2048) ∧ Real.sin (6467/2048) ≤ (-161214917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-995138849/1000000000) ≤ Real.cos (1659/512) ∧ Real.cos (1659/512) ≤ (-9951388489/10000000000)) ∧ ((-492409161/5000000000) ≤ Real.sin (1659/512) ∧ Real.sin (1659/512) ≤ (-984818321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-1969177317/2000000000) ≤ Real.cos (3397/1024) ∧ Real.cos (3397/1024) ≤ (-1230735823/1250000000)) ∧ ((-1748861737/10000000000) ≤ Real.sin (3397/1024) ∧ Real.sin (3397/1024) ≤ (-218607717/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-2423178997/2500000000) ≤ Real.cos (6943/2048) ∧ Real.cos (6943/2048) ≤ (-9692715987/10000000000)) ∧ ((-1229965121/5000000000) ≤ Real.sin (6943/2048) ∧ Real.sin (6943/2048) ≤ (-2459930241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((-4751024699/5000000000) ≤ Real.cos (7083/2048) ∧ Real.cos (7083/2048) ≤ (-9502049397/10000000000)) ∧ ((-311625693/1000000000) ≤ Real.sin (7083/2048) ∧ Real.sin (7083/2048) ≤ (-3116256929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((-1856321207/2000000000) ≤ Real.cos (7215/2048) ∧ Real.cos (7215/2048) ≤ (-4640803017/5000000000)) ∧ ((-3721799219/10000000000) ≤ Real.sin (7215/2048) ∧ Real.sin (7215/2048) ≤ (-1860899609/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((-451760603/500000000) ≤ Real.cos (7341/2048) ∧ Real.cos (7341/2048) ≤ (-9035212059/10000000000)) ∧ ((-4285433823/10000000000) ≤ Real.sin (7341/2048) ∧ Real.sin (7341/2048) ≤ (-2142716911/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((-132660949/156250000) ≤ Real.cos (3787/1024) ∧ Real.cos (3787/1024) ≤ (-1698060147/2000000000)) ∧ ((-5283445223/10000000000) ≤ Real.sin (3787/1024) ∧ Real.sin (3787/1024) ≤ (-2641722611/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt298 : ((-8197212293/10000000000) ≤ Real.cos (7683/2048) ∧ Real.cos (7683/2048) ≤ (-2049303073/2500000000)) ∧ ((-1431906741/2500000000) ≤ Real.sin (7683/2048) ∧ Real.sin (7683/2048) ≤ (-5727626963/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt299 : ((-3946458541/5000000000) ≤ Real.cos (1947/512) ∧ Real.cos (1947/512) ≤ (-7892917081/10000000000)) ∧ ((-6140184033/10000000000) ≤ Real.sin (1947/512) ∧ Real.sin (1947/512) ≤ (-191880751/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt300 : ((-1895953827/2500000000) ≤ Real.cos (493/128) ∧ Real.cos (493/128) ≤ (-7583815307/10000000000)) ∧ ((-3259054517/5000000000) ≤ Real.sin (493/128) ∧ Real.sin (493/128) ≤ (-6518109033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt301 : ((-7270060523/10000000000) ≤ Real.cos (499/128) ∧ Real.cos (499/128) ≤ (-3635030261/5000000000)) ∧ ((-6866310509/10000000000) ≤ Real.sin (499/128) ∧ Real.sin (499/128) ≤ (-1716577627/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt302 : ((-434648909/625000000) ≤ Real.cos (2019/512) ∧ Real.cos (2019/512) ≤ (-6954382543/10000000000)) ∧ ((-3592929287/5000000000) ≤ Real.sin (2019/512) ∧ Real.sin (2019/512) ≤ (-7185858573/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt303 : ((-3317819527/5000000000) ≤ Real.cos (8165/2048) ∧ Real.cos (8165/2048) ≤ (-6635639053/10000000000)) ∧ ((-7481196051/10000000000) ≤ Real.sin (8165/2048) ∧ Real.sin (8165/2048) ≤ (-149623921/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt304 : ((-1578932497/2500000000) ≤ Real.cos (8251/2048) ∧ Real.cos (8251/2048) ≤ (-6315729987/10000000000)) ∧ ((-484572761/625000000) ≤ Real.sin (8251/2048) ∧ Real.sin (8251/2048) ≤ (-310126567/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt305 : ((-5996414871/10000000000) ≤ Real.cos (4167/1024) ∧ Real.cos (4167/1024) ≤ (-599641487/1000000000)) ∧ ((-8002687593/10000000000) ≤ Real.sin (4167/1024) ∧ Real.sin (4167/1024) ≤ (-1000335949/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt306 : ((-5675295459/10000000000) ≤ Real.cos (8415/2048) ∧ Real.cos (8415/2048) ≤ (-2837647729/5000000000)) ∧ ((-2058382579/2500000000) ≤ Real.sin (8415/2048) ∧ Real.sin (8415/2048) ≤ (-1646706063/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt307 : ((-5361796163/10000000000) ≤ Real.cos (2123/512) ∧ Real.cos (2123/512) ≤ (-2680898081/5000000000)) ∧ ((-8441039149/10000000000) ≤ Real.sin (2123/512) ∧ Real.sin (2123/512) ≤ (-2110259787/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt308 : ((-5044934909/10000000000) ≤ Real.cos (1071/256) ∧ Real.cos (1071/256) ≤ (-1261233727/2500000000)) ∧ ((-1726830991/2000000000) ≤ Real.sin (1071/256) ∧ Real.sin (1071/256) ≤ (-4317077477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt309 : ((-4734035131/10000000000) ≤ Real.cos (8641/2048) ∧ Real.cos (8641/2048) ≤ (-473403513/1000000000)) ∧ ((-8808456811/10000000000) ≤ Real.sin (8641/2048) ∧ Real.sin (8641/2048) ≤ (-880845681/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt310 : ((-4425880433/10000000000) ≤ Real.cos (1089/256) ∧ Real.cos (1089/256) ≤ (-276617527/625000000)) ∧ ((-8967250549/10000000000) ≤ Real.sin (1089/256) ∧ Real.sin (1089/256) ≤ (-2241812637/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt311 : ((3370485489/5000000000) ≤ Real.cos (851/1024) ∧ Real.cos (851/1024) ≤ (6740970979/10000000000)) ∧ ((1477285487/2000000000) ≤ Real.sin (851/1024) ∧ Real.sin (851/1024) ≤ (1846606859/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt312 : ((502365129/2000000000) ≤ Real.cos (2697/2048) ∧ Real.cos (2697/2048) ≤ (1255912823/5000000000)) ∧ ((9679397291/10000000000) ≤ Real.sin (2697/2048) ∧ Real.sin (2697/2048) ≤ (2419849323/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt313 : ((-911862053/10000000000) ≤ Real.cos (851/512) ∧ Real.cos (851/512) ≤ (-227965513/2500000000)) ∧ ((2489584649/2500000000) ≤ Real.sin (851/512) ∧ Real.sin (851/512) ≤ (9958338597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt314 : ((-3507790563/10000000000) ≤ Real.cos (3951/2048) ∧ Real.cos (3951/2048) ≤ (-1753895281/5000000000)) ∧ ((4682291249/5000000000) ≤ Real.sin (3951/2048) ∧ Real.sin (3951/2048) ≤ (9364582499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt315 : ((-2728201097/5000000000) ≤ Real.cos (4399/2048) ∧ Real.cos (4399/2048) ≤ (-5456402193/10000000000)) ∧ ((8380195409/10000000000) ≤ Real.sin (4399/2048) ∧ Real.sin (4399/2048) ≤ (838019541/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt316 : ((-6905227237/10000000000) ≤ Real.cos (2389/1024) ∧ Real.cos (2389/1024) ≤ (-1726306809/2500000000)) ∧ ((1446621399/2000000000) ≤ Real.sin (2389/1024) ∧ Real.sin (2389/1024) ≤ (1808276749/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt317 : ((-248980883/312500000) ≤ Real.cos (5105/2048) ∧ Real.cos (5105/2048) ≤ (-1593477651/2000000000)) ∧ ((1208647581/2000000000) ≤ Real.sin (5105/2048) ∧ Real.sin (5105/2048) ≤ (3021618953/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt318 : ((-1092564957/1250000000) ≤ Real.cos (5395/2048) ∧ Real.cos (5395/2048) ≤ (-1748103931/2000000000)) ∧ ((2429162209/5000000000) ≤ Real.sin (5395/2048) ∧ Real.sin (5395/2048) ≤ (4858324419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt319 : ((-2320418087/2500000000) ≤ Real.cos (5653/2048) ∧ Real.cos (5653/2048) ≤ (-9281672347/10000000000)) ∧ ((3721633839/10000000000) ≤ Real.sin (5653/2048) ∧ Real.sin (5653/2048) ≤ (46520423/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt320 : ((-2411363489/2500000000) ≤ Real.cos (5887/2048) ∧ Real.cos (5887/2048) ≤ (-1929090791/2000000000)) ∧ ((1319584971/5000000000) ≤ Real.sin (5887/2048) ∧ Real.sin (5887/2048) ≤ (2639169943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt321 : ((-9868115413/10000000000) ≤ Real.cos (6101/2048) ∧ Real.cos (6101/2048) ≤ (-2467028853/2500000000)) ∧ ((1618733519/10000000000) ≤ Real.sin (6101/2048) ∧ Real.sin (6101/2048) ≤ (20234169/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt322 : ((-4988819953/5000000000) ≤ Real.cos (6297/2048) ∧ Real.cos (6297/2048) ≤ (-1995527981/2000000000)) ∧ ((334178813/5000000000) ≤ Real.sin (6297/2048) ∧ Real.sin (6297/2048) ≤ (668357627/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt323 : ((-1249698019/1250000000) ≤ Real.cos (6479/2048) ∧ Real.cos (6479/2048) ≤ (-9997584151/10000000000)) ∧ ((-4395959/200000000) ≤ Real.sin (6479/2048) ∧ Real.sin (6479/2048) ≤ (-219797949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt324 : ((-248623419/250000000) ≤ Real.cos (6649/2048) ∧ Real.cos (6649/2048) ≤ (-9944936759/10000000000)) ∧ ((-20959321/200000000) ≤ Real.sin (6649/2048) ∧ Real.sin (6649/2048) ≤ (-1047966049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt325 : ((-1229323391/1250000000) ≤ Real.cos (6807/2048) ∧ Real.cos (6807/2048) ≤ (-9834587127/10000000000)) ∧ ((-1811324387/10000000000) ≤ Real.sin (6807/2048) ∧ Real.sin (6807/2048) ≤ (-905662193/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt326 : ((-2419226507/2500000000) ≤ Real.cos (1739/512) ∧ Real.cos (1739/512) ≤ (-9676906027/10000000000)) ∧ ((-25214063/100000000) ≤ Real.sin (1739/512) ∧ Real.sin (1739/512) ≤ (-2521406299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt327 : ((-2370519293/2500000000) ≤ Real.cos (887/256) ∧ Real.cos (887/256) ≤ (-9482077171/10000000000)) ∧ ((-3176509487/10000000000) ≤ Real.sin (887/256) ∧ Real.sin (887/256) ≤ (-1588254743/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt328 : ((-4627973691/5000000000) ≤ Real.cos (7229/2048) ∧ Real.cos (7229/2048) ≤ (-9255947381/10000000000)) ∧ ((-946290061/2500000000) ≤ Real.sin (7229/2048) ∧ Real.sin (7229/2048) ≤ (-3785160243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt329 : ((-9005706223/10000000000) ≤ Real.cos (7355/2048) ∧ Real.cos (7355/2048) ≤ (-4502853111/5000000000)) ∧ ((-2173548679/5000000000) ≤ Real.sin (7355/2048) ∧ Real.sin (7355/2048) ≤ (-4347097357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt330 : ((-8735684313/10000000000) ≤ Real.cos (7475/2048) ∧ Real.cos (7475/2048) ≤ (-1091960539/1250000000)) ∧ ((-608376677/1250000000) ≤ Real.sin (7475/2048) ∧ Real.sin (7475/2048) ≤ (-973402683/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt331 : ((-8451376247/10000000000) ≤ Real.cos (7589/2048) ∧ Real.cos (7589/2048) ≤ (-4225688123/5000000000)) ∧ ((-213819511/400000000) ≤ Real.sin (7589/2048) ∧ Real.sin (7589/2048) ≤ (-2672743887/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt332 : ((-815504241/1000000000) ≤ Real.cos (3849/1024) ∧ Real.cos (3849/1024) ≤ (-8155042409/10000000000)) ∧ ((-5787510977/10000000000) ≤ Real.sin (3849/1024) ∧ Real.sin (3849/1024) ≤ (-90429859/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt333 : ((-7847733729/10000000000) ≤ Real.cos (7803/2048) ∧ Real.cos (7803/2048) ≤ (-245241679/312500000)) ∧ ((-247913131/400000000) ≤ Real.sin (7803/2048) ∧ Real.sin (7803/2048) ≤ (-3098914137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt334 : ((-3767936133/5000000000) ≤ Real.cos (7903/2048) ∧ Real.cos (7903/2048) ≤ (-1507174453/2000000000)) ∧ ((-102710613/156250000) ≤ Real.sin (7903/2048) ∧ Real.sin (7903/2048) ≤ (-6573479231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt335 : ((-1443915123/2000000000) ≤ Real.cos (7999/2048) ∧ Real.cos (7999/2048) ≤ (-3609787807/5000000000)) ∧ ((-6919373379/10000000000) ≤ Real.sin (7999/2048) ∧ Real.sin (7999/2048) ≤ (-3459686689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt336 : ((-1379606273/2000000000) ≤ Real.cos (2023/512) ∧ Real.cos (2023/512) ≤ (-1724507841/2500000000)) ∧ ((-7239969841/10000000000) ≤ Real.sin (2023/512) ∧ Real.sin (2023/512) ≤ (-90499623/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt337 : ((-3288495151/5000000000) ≤ Real.cos (8181/2048) ∧ Real.cos (8181/2048) ≤ (-6576990301/10000000000)) ∧ ((-7532808147/10000000000) ≤ Real.sin (8181/2048) ∧ Real.sin (8181/2048) ≤ (-3766404073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt338 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt339 : ((-5929780491/10000000000) ≤ Real.cos (8351/2048) ∧ Real.cos (8351/2048) ≤ (-592978049/1000000000)) ∧ ((-4026093123/5000000000) ≤ Real.sin (8351/2048) ∧ Real.sin (8351/2048) ≤ (-1610437249/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt340 : ((-2805399231/5000000000) ≤ Real.cos (8431/2048) ∧ Real.cos (8431/2048) ≤ (-5610798461/10000000000)) ∧ ((-1655523369/2000000000) ≤ Real.sin (8431/2048) ∧ Real.sin (8431/2048) ≤ (-2069404211/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt341 : ((-5291545027/10000000000) ≤ Real.cos (8509/2048) ∧ Real.cos (8509/2048) ≤ (-2645772513/5000000000)) ∧ ((-8485254931/10000000000) ≤ Real.sin (8509/2048) ∧ Real.sin (8509/2048) ≤ (-848525493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt342 : ((-310818231/625000000) ≤ Real.cos (8585/2048) ∧ Real.cos (8585/2048) ≤ (-994618339/2000000000)) ∧ ((-8675733917/10000000000) ≤ Real.sin (8585/2048) ∧ Real.sin (8585/2048) ≤ (-2168933479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt343 : ((-1165188951/2500000000) ≤ Real.cos (4329/1024) ∧ Real.cos (4329/1024) ≤ (-4660755803/10000000000)) ∧ ((-8847449087/10000000000) ≤ Real.sin (4329/1024) ∧ Real.sin (4329/1024) ≤ (-4423724543/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt344 : ((-34810349/80000000) ≤ Real.cos (8729/2048) ∧ Real.cos (8729/2048) ≤ (-543911703/1250000000)) ∧ ((-9003679459/10000000000) ≤ Real.sin (8729/2048) ∧ Real.sin (8729/2048) ≤ (-4501839729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt345 : ((-2022767511/5000000000) ≤ Real.cos (4399/1024) ∧ Real.cos (4399/1024) ≤ (-4045535021/10000000000)) ∧ ((-9145143323/10000000000) ≤ Real.sin (4399/1024) ∧ Real.sin (4399/1024) ≤ (-4572571661/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp346 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt348 : ((6748181071/10000000000) ≤ Real.cos (425/512) ∧ Real.cos (425/512) ≤ (421761317/625000000)) ∧ ((1475968187/2000000000) ≤ Real.sin (425/512) ∧ Real.sin (425/512) ≤ (922480117/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt349 : ((2521276983/10000000000) ≤ Real.cos (2695/2048) ∧ Real.cos (2695/2048) ≤ (315159623/1250000000)) ∧ ((9676939721/10000000000) ≤ Real.sin (2695/2048) ∧ Real.sin (2695/2048) ≤ (4838469861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt350 : ((-446205223/5000000000) ≤ Real.cos (425/256) ∧ Real.cos (425/256) ≤ (-178482089/2000000000)) ∧ ((9960100581/10000000000) ≤ Real.sin (425/256) ∧ Real.sin (425/256) ≤ (4980050291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt351 : ((-698813831/2000000000) ≤ Real.cos (987/512) ∧ Real.cos (987/512) ≤ (-1747034577/5000000000)) ∧ ((4684855407/5000000000) ≤ Real.sin (987/512) ∧ Real.sin (987/512) ≤ (1873942163/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt352 : ((-1360006057/2500000000) ≤ Real.cos (4395/2048) ∧ Real.cos (4395/2048) ≤ (-5440024227/10000000000)) ∧ ((4195418227/5000000000) ≤ Real.sin (4395/2048) ∧ Real.sin (4395/2048) ≤ (1678167291/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt353 : ((-6887547723/10000000000) ≤ Real.cos (4773/2048) ∧ Real.cos (4773/2048) ≤ (-3443773861/5000000000)) ∧ ((7249943887/10000000000) ≤ Real.sin (4773/2048) ∧ Real.sin (4773/2048) ≤ (453121493/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt354 : ((-248519079/312500000) ≤ Real.cos (1275/512) ∧ Real.cos (1275/512) ≤ (-7952610527/10000000000)) ∧ ((6062671507/10000000000) ≤ Real.sin (1275/512) ∧ Real.sin (1275/512) ≤ (1515667877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt355 : ((-4363124397/5000000000) ≤ Real.cos (5389/2048) ∧ Real.cos (5389/2048) ≤ (-8726248793/10000000000)) ∧ ((4883910523/10000000000) ≤ Real.sin (5389/2048) ∧ Real.sin (5389/2048) ≤ (1220977631/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt356 : ((-370902347/400000000) ≤ Real.cos (353/128) ∧ Real.cos (353/128) ≤ (-4636279337/5000000000)) ∧ ((1872141529/5000000000) ≤ Real.sin (353/128) ∧ Real.sin (353/128) ≤ (3744283059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt357 : ((-9638981931/10000000000) ≤ Real.cos (2941/1024) ∧ Real.cos (2941/1024) ≤ (-963898193/1000000000)) ∧ ((106508421/400000000) ≤ Real.sin (2941/1024) ∧ Real.sin (2941/1024) ≤ (1331355263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt358 : ((-9863330687/10000000000) ≤ Real.cos (6095/2048) ∧ Real.cos (6095/2048) ≤ (-4931665343/5000000000)) ∧ ((65905481/400000000) ≤ Real.sin (6095/2048) ∧ Real.sin (6095/2048) ≤ (823818513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt359 : ((-997563901/1000000000) ≤ Real.cos (6291/2048) ∧ Real.cos (6291/2048) ≤ (-9975639009/10000000000)) ∧ ((348793041/5000000000) ≤ Real.sin (6291/2048) ∧ Real.sin (6291/2048) ≤ (697586083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt360 : ((-1999637037/2000000000) ≤ Real.cos (6473/2048) ∧ Real.cos (6473/2048) ≤ (-312443287/312500000)) ∧ ((-47626813/2500000000) ≤ Real.sin (6473/2048) ∧ Real.sin (6473/2048) ≤ (-190507251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt361 : ((-4974230289/5000000000) ≤ Real.cos (3321/1024) ∧ Real.cos (3321/1024) ≤ (-9948460577/10000000000)) ∧ ((-7921629/78125000) ≤ Real.sin (3321/1024) ∧ Real.sin (3321/1024) ≤ (-1013968511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt362 : ((-9839851529/10000000000) ≤ Real.cos (6801/2048) ∧ Real.cos (6801/2048) ≤ (-1229981441/1250000000)) ∧ ((-445626097/2500000000) ≤ Real.sin (6801/2048) ∧ Real.sin (6801/2048) ≤ (-1782504387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt363 : ((-4842733787/5000000000) ≤ Real.cos (6949/2048) ∧ Real.cos (6949/2048) ≤ (-9685467573/10000000000)) ∧ ((-1244158137/5000000000) ≤ Real.sin (6949/2048) ∧ Real.sin (6949/2048) ≤ (-2488316273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt364 : ((-4745671323/5000000000) ≤ Real.cos (3545/1024) ∧ Real.cos (3545/1024) ≤ (-1898268529/2000000000)) ∧ ((-3148716371/10000000000) ≤ Real.sin (3545/1024) ∧ Real.sin (3545/1024) ≤ (-314871637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt365 : ((-185376617/200000000) ≤ Real.cos (3611/1024) ∧ Real.cos (3611/1024) ≤ (-9268830849/10000000000)) ∧ ((-469187707/1250000000) ≤ Real.sin (3611/1024) ∧ Real.sin (3611/1024) ≤ (-750700331/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt366 : ((-9020511833/10000000000) ≤ Real.cos (1837/512) ∧ Real.cos (1837/512) ≤ (-1127563979/1250000000)) ∧ ((-4316290803/10000000000) ≤ Real.sin (1837/512) ∧ Real.sin (1837/512) ≤ (-2158145401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt367 : ((-8752268553/10000000000) ≤ Real.cos (1867/512) ∧ Real.cos (1867/512) ≤ (-1094033569/1250000000)) ∧ ((-4837126749/10000000000) ≤ Real.sin (1867/512) ∧ Real.sin (1867/512) ≤ (-1209281687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt368 : ((-1693919511/2000000000) ≤ Real.cos (3791/1024) ∧ Real.cos (3791/1024) ≤ (-4234798777/5000000000)) ∧ ((-5316570067/10000000000) ≤ Real.sin (3791/1024) ∧ Real.sin (3791/1024) ≤ (-2658285033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt369 : ((-8174776267/10000000000) ≤ Real.cos (7691/2048) ∧ Real.cos (7691/2048) ≤ (-4087388133/5000000000)) ∧ ((-1151920709/2000000000) ≤ Real.sin (7691/2048) ∧ Real.sin (7691/2048) ≤ (-719950443/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt370 : ((-7871884061/10000000000) ≤ Real.cos (7795/2048) ∧ Real.cos (7795/2048) ≤ (-393594203/500000000)) ∧ ((-3083562929/5000000000) ≤ Real.sin (7795/2048) ∧ Real.sin (7795/2048) ≤ (-6167125857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt371 : ((-189037309/250000000) ≤ Real.cos (7895/2048) ∧ Real.cos (7895/2048) ≤ (-7561492359/10000000000)) ∧ ((-3271996077/5000000000) ≤ Real.sin (7895/2048) ∧ Real.sin (7895/2048) ≤ (-6543992153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt372 : ((-1811637317/2500000000) ≤ Real.cos (7991/2048) ∧ Real.cos (7991/2048) ≤ (-7246549267/10000000000)) ∧ ((-6891119193/10000000000) ≤ Real.sin (7991/2048) ∧ Real.sin (7991/2048) ≤ (-861389899/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt373 : ((-6926259797/10000000000) ≤ Real.cos (2021/512) ∧ Real.cos (2021/512) ≤ (-1731564949/2500000000)) ∧ ((-3606484619/5000000000) ≤ Real.sin (2021/512) ∧ Real.sin (2021/512) ≤ (-7212969237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt374 : ((-165159127/250000000) ≤ Real.cos (8173/2048) ∧ Real.cos (8173/2048) ≤ (-6606365079/10000000000)) ∧ ((-3753529687/5000000000) ≤ Real.sin (8173/2048) ∧ Real.sin (8173/2048) ≤ (-7507059373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt375 : ((-3142698041/5000000000) ≤ Real.cos (8259/2048) ∧ Real.cos (8259/2048) ≤ (-6285396081/10000000000)) ∧ ((-7777775781/10000000000) ≤ Real.sin (8259/2048) ∧ Real.sin (8259/2048) ≤ (-388888789/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt376 : ((-5965108703/10000000000) ≤ Real.cos (4171/1024) ∧ Real.cos (4171/1024) ≤ (-2982554351/5000000000)) ∧ ((-8026049973/10000000000) ≤ Real.sin (4171/1024) ∧ Real.sin (4171/1024) ≤ (-2006512493/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt377 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt378 : ((-5324650099/10000000000) ≤ Real.cos (8501/2048) ∧ Real.cos (8501/2048) ≤ (-2662325049/5000000000)) ∧ ((-2116130037/2500000000) ≤ Real.sin (8501/2048) ∧ Real.sin (8501/2048) ≤ (-8464520147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt379 : ((-5011169337/10000000000) ≤ Real.cos (67/16) ∧ Real.cos (67/16) ≤ (-626396167/1250000000)) ∧ ((-270431119/312500000) ≤ Real.sin (67/16) ∧ Real.sin (67/16) ≤ (-8653795807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt380 : ((-2349795533/5000000000) ≤ Real.cos (8649/2048) ∧ Real.cos (8649/2048) ≤ (-939918213/2000000000)) ∧ ((-4413440943/5000000000) ≤ Real.sin (8649/2048) ∧ Real.sin (8649/2048) ≤ (-1765376377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt381 : ((-4386430961/10000000000) ≤ Real.cos (8721/2048) ∧ Real.cos (8721/2048) ≤ (-54830387/125000000)) ∧ ((-8986613569/10000000000) ≤ Real.sin (8721/2048) ∧ Real.sin (8721/2048) ≤ (-140415837/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt382 : ((-2040613641/5000000000) ≤ Real.cos (4395/1024) ∧ Real.cos (4395/1024) ≤ (-4081227281/10000000000)) ∧ ((-28528971/31250000) ≤ Real.sin (4395/1024) ∧ Real.sin (4395/1024) ≤ (-9129270719/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt383 : ((-1890217047/5000000000) ≤ Real.cos (8857/2048) ∧ Real.cos (8857/2048) ≤ (-3780434093/10000000000)) ∧ ((-9257878703/10000000000) ≤ Real.sin (8857/2048) ∧ Real.sin (8857/2048) ≤ (-4628939351/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt384 : ((-3484750373/10000000000) ≤ Real.cos (4461/1024) ∧ Real.cos (4461/1024) ≤ (-871187593/2500000000)) ∧ ((-1171647577/1250000000) ≤ Real.sin (4461/1024) ∧ Real.sin (4461/1024) ≤ (-1874636123/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt385 : ((-3190184751/10000000000) ≤ Real.cos (4493/1024) ∧ Real.cos (4493/1024) ≤ (-12760739/40000000)) ∧ ((-1895496993/2000000000) ≤ Real.sin (4493/1024) ∧ Real.sin (4493/1024) ≤ (-2369371241/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt386 : ((-580370153/2000000000) ≤ Real.cos (1131/256) ∧ Real.cos (1131/256) ≤ (-725462691/2500000000)) ∧ ((-9569705437/10000000000) ≤ Real.sin (1131/256) ∧ Real.sin (1131/256) ≤ (-2392426359/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt387 : ((-653892659/2500000000) ≤ Real.cos (9109/2048) ∧ Real.cos (9109/2048) ≤ (-523114127/2000000000)) ∧ ((-9651880141/10000000000) ≤ Real.sin (9109/2048) ∧ Real.sin (9109/2048) ≤ (-482594007/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt388 : ((-23364667/100000000) ≤ Real.cos (573/128) ∧ Real.cos (573/128) ≤ (-2336466699/10000000000)) ∧ ((-9723215691/10000000000) ≤ Real.sin (573/128) ∧ Real.sin (573/128) ≤ (-972321569/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt389 : ((-258122489/1250000000) ≤ Real.cos (9225/2048) ∧ Real.cos (9225/2048) ≤ (-2064979911/10000000000)) ∧ ((-1956894049/2000000000) ≤ Real.sin (9225/2048) ∧ Real.sin (9225/2048) ≤ (-2446117561/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt390 : ((-1791893649/10000000000) ≤ Real.cos (4641/1024) ∧ Real.cos (4641/1024) ≤ (-111993353/625000000)) ∧ ((-9838146023/10000000000) ≤ Real.sin (4641/1024) ∧ Real.sin (4641/1024) ≤ (-4919073011/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt391 : ((-1527071251/10000000000) ≤ Real.cos (9337/2048) ∧ Real.cos (9337/2048) ≤ (-1221657/8000000)) ∧ ((-7720871/7812500) ≤ Real.sin (9337/2048) ∧ Real.sin (9337/2048) ≤ (-9882714879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt392 : ((-632995623/5000000000) ≤ Real.cos (9391/2048) ∧ Real.cos (9391/2048) ≤ (-253198249/2000000000)) ∧ ((-1983907923/2000000000) ≤ Real.sin (9391/2048) ∧ Real.sin (9391/2048) ≤ (-4959769807/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt393 : ((-504444579/5000000000) ≤ Real.cos (2361/512) ∧ Real.cos (2361/512) ≤ (-1008889157/10000000000)) ∧ ((-4974488483/5000000000) ≤ Real.sin (2361/512) ∧ Real.sin (2361/512) ≤ (-1989795393/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt394 : ((-190212279/2500000000) ≤ Real.cos (9495/2048) ∧ Real.cos (9495/2048) ≤ (-152169823/2000000000)) ∧ ((-9971013421/10000000000) ≤ Real.sin (9495/2048) ∧ Real.sin (9495/2048) ≤ (-498550671/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (381/320) ≤ t) (h4 : t ≤ (1527/1280)) : ZC σ t := by
  refine ⟨35, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (1527/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (865367/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (867241/1048576) := imul_nn (865367/1048576) (867241/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (423/512) (937/1048576) (by norm_num) hx2
  have hc2 : (6770383343/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3391763993/5000000000) := cos_encl2 _ (423/512) (isub (6770383343/10000000000) (3391763993/5000000000) (imul_nn (6776954311/10000000000) (3388478509/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-821371/1250000000) (821371/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7347365839/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3679740229/5000000000) := sin_encl2 _ (423/512) (iadd (7347365839/10000000000) (3679740229/5000000000) (imul_nn (91917771/125000000) (7353424617/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6055841/10000000000) (6055841/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2387219063/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4796679771/10000000000) := imul_nn (2387219063/5000000000) (4796679771/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (647665387/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1040787953/2000000000) := imul_nn (647665387/1250000000) (1040787953/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7387219063/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14796679771/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (647665387/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1040787953/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1371069/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1374275/1048576) := imul_nn (1371069/1048576) (1374275/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2681/2048) (1603/1048576) (by norm_num) hx3
  have hc3 : (1286299329/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (520427069/2000000000) := cos_encl2 _ (2681/2048) (isub (1286299329/5000000000) (520427069/2000000000) (imul_nn (2587365489/10000000000) (1293684257/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-14766831/10000000000) (14766831/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (120693897/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9663433877/10000000000) := sin_encl2 _ (2681/2048) (iadd (120693897/125000000) (9663433877/10000000000) (imul_nn (4829733587/5000000000) (9659478463/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1977707/5000000000) (1977707/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1478929699/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1502343981/10000000000) := imul_nn (1478929699/10000000000) (1502343981/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5550738769/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5579187779/10000000000) := imul_nn (5550738769/10000000000) (5579187779/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (650134713/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2037377969/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2146412373/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1347890943/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (867241/524288) := imul_nn (865367/524288) (867241/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (423/256) (937/524288) (by norm_num) hx4
  have hc4 : (-52023949/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-15935139/200000000) := cos_encl2 _ (423/256) (isub (-52023949/625000000) (-15935139/200000000) (imul_py (-407285359/5000000000) (-101821177/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-8906233/5000000000) (8906233/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4982648401/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9968224301/10000000000) := sin_encl2 _ (423/256) (iadd (4982648401/5000000000) (9968224301/10000000000) (imul_nn (622922037/625000000) (9966768511/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-145579/1000000000) (145579/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-104047923/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-198113437/5000000000) := imul_px (-104047923/2500000000) (-198113437/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2477868817/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4984113339/10000000000) := imul_nn (2477868817/5000000000) (4984113339/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15837176133/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7951398439/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15687799499/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15767240883/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (502249/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (503319/262144) := imul_nn (502249/262144) (503319/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (491/256) (535/262144) (by norm_num) hx5
  have hc5 : (-171079697/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3383204809/10000000000) := cos_encl2 _ (491/256) (isub (-171079697/500000000) (-3383204809/10000000000) (imul_py (-1701201459/5000000000) (-3402395831/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9595511/5000000000) (9595511/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9396421839/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4705164551/5000000000) := sin_encl2 _ (491/256) (iadd (9396421839/10000000000) (4705164551/5000000000) (imul_nn (4701682839/5000000000) (9403385263/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6943839/10000000000) (6943839/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-765091961/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-300706471/2000000000) := imul_px (-765091961/5000000000) (-300706471/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (835174047/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (841685749/2000000000) := imul_nn (835174047/2000000000) (841685749/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (14306992211/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14399264523/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9931834867/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4993917407/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2236607/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2241345/1048576) := imul_nn (2236607/1048576) (2241345/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4373/2048) (2369/1048576) (by norm_num) hx6
  have hc6 : (-1342166029/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1332618633/2500000000) := cos_encl2 _ (4373/2048) (isub (-1342166029/2500000000) (-1332618633/2500000000) (imul_py (-5349576151/10000000000) (-5349562497/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-3817593/2000000000) (3817593/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (168733627/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4230437511/5000000000) := sin_encl2 _ (4373/2048) (iadd (168733627/200000000) (4230437511/5000000000) (imul_nn (2112191851/2500000000) (1056098621/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6043027/5000000000) (6043027/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-547937167/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2160978389/10000000000) := imul_px (-547937167/2500000000) (-2160978389/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (855059243/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1727069449/5000000000) := imul_nn (855059243/2500000000) (1727069449/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12115243543/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6119143067/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11641953353/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11714904263/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (151837/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (152163/65536) := imul_nn (151837/65536) (152163/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2375/1024) (163/65536) (by norm_num) hx7
  have hc7 : (-852989751/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-33937253/50000000) := cos_encl2 _ (2375/1024) (isub (-852989751/1250000000) (-33937253/50000000) (imul_py (-680569483/1000000000) (-3402836889/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9111589/5000000000) (9111589/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7309885793/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7343762469/10000000000) := sin_encl2 _ (2375/1024) (iadd (7309885793/10000000000) (7343762469/10000000000) (imul_nn (7326812799/10000000000) (7326835463/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-8463503/5000000000) (8463503/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2579199549/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2545987801/10000000000) := imul_px (-2579199549/10000000000) (-2545987801/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2741954403/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2775682361/10000000000) := imul_nn (2741954403/10000000000) (2775682361/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4768021997/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9692298333/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26025861109/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26205490887/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2596101/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2601723/1048576) := imul_nn (2596101/1048576) (2601723/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1269/512) (2811/1048576) (by norm_num) hx8
  have hc8 : (-3948760279/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3932244727/5000000000) := cos_encl2 _ (1269/512) (isub (-3948760279/5000000000) (-3932244727/5000000000) (imul_py (-3940509583/5000000000) (-3940495423/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-1031337/625000000) (1031337/625000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1533574589/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (617657501/1000000000) := sin_encl2 _ (1269/512) (iadd (1533574589/2500000000) (617657501/1000000000) (imul_nn (6155425623/10000000000) (6155447743/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-21127267/10000000000) (21127267/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-27921963/100000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-275802177/1000000000) := imul_px (-27921963/100000000) (-275802177/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (2151255781/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2183749921/10000000000) := imul_nn (2151255781/10000000000) (2183749921/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3371923847/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6934276563/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2817711689/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3548655101/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (685787/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (687141/262144) := imul_nn (685787/262144) (687141/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5363/2048) (677/262144) (by norm_num) hx9
  have hc9 : (-867644251/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-346024703/400000000) := cos_encl2 _ (5363/2048) (isub (-867644251/1000000000) (-346024703/400000000) (imul_py (-8663544489/10000000000) (-2165878899/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-12898021/10000000000) (12898021/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2485952871/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2508335237/5000000000) := sin_encl2 _ (5363/2048) (iadd (2485952871/5000000000) (2508335237/5000000000) (imul_nn (249713989/500000000) (1248574109/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11187019/5000000000) (11187019/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2892148883/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-285889459/1000000000) := imul_px (-2892148883/10000000000) (-285889459/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (1643137533/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1672224289/10000000000) := imul_nn (1643137533/10000000000) (1672224289/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3851698811/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4075381973/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29820254423/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30061465097/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2874533/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2880347/1048576) := imul_nn (2874533/1048576) (2880347/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1405/512) (2907/1048576) (by norm_num) hx10
  have hc10 : (-9231233169/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4604867997/5000000000) := cos_encl2 _ (1405/512) (isub (-9231233169/10000000000) (-4604867997/5000000000) (imul_py (-9220502299/10000000000) (-576279179/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1073087/1000000000) (1073087/1000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1922562637/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (974066181/2500000000) := sin_encl2 _ (1405/512) (iadd (1922562637/5000000000) (974066181/2500000000) (imul_nn (3870687561/10000000000) (3870702437/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-25562287/10000000000) (25562287/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2919173599/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2886295307/10000000000) := imul_px (-2919173599/10000000000) (-2886295307/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (4820189/40000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (616053831/5000000000) := imul_nn (4820189/40000000) (616053831/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (233131303/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (594543333/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31025301673/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31293572759/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1499897/524288) := imul_nn (1496839/524288) (1499897/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5853/2048) (1529/524288) (by norm_num) hx11
  have hc11 : (-9608475071/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-959210901/1000000000) := cos_encl2 _ (5853/2048) (isub (-9608475071/10000000000) (-959210901/1000000000) (imul_py (-4800156227/5000000000) (-9600271627/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8162617/10000000000) (8162617/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2770918867/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2826926247/10000000000) := sin_encl2 _ (5853/2048) (iadd (2770918867/10000000000) (2826926247/10000000000) (imul_nn (559783321/2000000000) (2798928509/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-13998869/5000000000) (13998869/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-289706541/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-179072813/625000000) := imul_px (-289706541/1000000000) (-179072813/625000000) hp11 hc11 (by norm_num)
  have hi11 : (103459257/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (852350679/10000000000) := imul_nn (103459257/1250000000) (852350679/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-982270099/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-838039171/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31852975729/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16072961719/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (48471/16384) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (48569/16384) := imul_nn (48471/16384) (48569/16384) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6065/2048) (49/16384) (by norm_num) hx12
  have hc12 : (-9843497229/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9832734853/10000000000) := cos_encl2 _ (6065/2048) (isub (-9843497229/10000000000) (-9832734853/10000000000) (imul_py (-9838138041/10000000000) (-9838094041/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-1339797/2500000000) (1339797/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (352501263/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (227670077/1250000000) := sin_encl2 _ (6065/2048) (iadd (352501263/2000000000) (227670077/1250000000) (imul_nn (895964729/5000000000) (1791937473/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-29423143/10000000000) (29423143/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2841574597/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2811045823/10000000000) := imul_px (-2841574597/10000000000) (-2811045823/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (251938351/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (262890919/5000000000) := imul_nn (251938351/5000000000) (262890919/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-961222959/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-897424833/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32356852431/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8167926319/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1604513/524288) := imul_nn (1601119/524288) (1604513/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6261/2048) (1697/524288) (by norm_num) hx13
  have hc13 : (-2491770307/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2490391933/2500000000) := cos_encl2 _ (6261/2048) (isub (-2491770307/2500000000) (-2490391933/2500000000) (imul_py (-9964350579/10000000000) (-9964298381/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-2730649/10000000000) (2730649/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (405688401/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875885859/10000000000) := sin_encl2 _ (6261/2048) (iadd (405688401/5000000000) (875885859/10000000000) (imul_nn (2636341/31250000) (843633541/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-16126159/5000000000) (16126159/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-69109311/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2735296567/10000000000) := imul_px (-69109311/250000000) (-2735296567/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (222791857/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (6073179/250000000) := imul_nn (222791857/10000000000) (6073179/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1514097447/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1805605183/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (254528471/78125000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8228658109/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1647169/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1650623/524288) := imul_nn (1647169/524288) (1650623/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6441/2048) (1727/524288) (by norm_num) hx14
  have hc14 : (-2500013541/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999774149/10000000000) := cos_encl2 _ (6441/2048) (isub (-2500013541/2500000000) (-9999774149/10000000000) (imul_py (-9999941283/10000000000) (-999988703/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-112881/10000000000) (112881/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-16802107/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-265761/2000000000) := sin_encl2 _ (6441/2048) (iadd (-16802107/2500000000) (-265761/2000000000) (imul_py (-3426871/1000000000) (-34268523/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-16469859/5000000000) (16469859/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-167039271/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-82660667/312500000) := imul_px (-167039271/625000000) (-82660667/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-8981109/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-70299/2000000000) := imul_px (-8981109/5000000000) (-70299/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-10243115571/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2466890519/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3256168207/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32914280941/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1690447/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1693873/524288) := imul_nn (1690447/524288) (1693873/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3305/1024) (1713/524288) (by norm_num) hx15
  have hc15 : (-4982946733/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4980115481/5000000000) := cos_encl2 _ (3305/1024) (isub (-4982946733/5000000000) (-4980115481/5000000000) (imul_py (-2490772201/2500000000) (-1245379453/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1402331/5000000000) (1402331/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-890958651/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-412924751/5000000000) := sin_encl2 _ (3305/1024) (iadd (-890958651/10000000000) (-412924751/5000000000) (imul_py (-26825199/312500000) (-171680357/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-32552283/10000000000) (32552283/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-321648011/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-636164531/2500000000) := imul_px (-321648011/1250000000) (-636164531/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-46008933/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-210989549/10000000000) := imul_px (-46008933/2000000000) (-210989549/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-12816299659/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-62061101/50000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (6466327481/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31936808/9765625) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3461125/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3468283/1048576) := imul_nn (3461125/1048576) (3468283/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6767/2048) (3579/1048576) (by norm_num) hx16
  have hc16 : (-9873612231/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9631351/9765625) := cos_encl2 _ (6767/2048) (isub (-9873612231/10000000000) (-9631351/9765625) (imul_py (-9868086569/10000000000) (-4934014543/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-2762831/5000000000) (2762831/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-330518221/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1585218159/10000000000) := sin_encl2 _ (6767/2048) (iadd (-330518221/2000000000) (-1585218159/10000000000) (imul_py (-404727337/2500000000) (-404724979/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-33681757/10000000000) (33681757/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-493680847/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2439064983/10000000000) := imul_px (-493680847/2000000000) (-2439064983/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-206573987/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-196017681/5000000000) := imul_px (-206573987/5000000000) (-196017681/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-7642351947/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-14851285183/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31918489431/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3231125603/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3536841/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3544119/1048576) := imul_nn (3536841/1048576) (3544119/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6915/2048) (3639/1048576) (by norm_num) hx17
  have hc17 : (-9733517249/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4858653023/5000000000) := cos_encl2 _ (6915/2048) (isub (-9733517249/10000000000) (-4858653023/5000000000) (imul_py (-9725440931/10000000000) (-2431345591/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-4038159/5000000000) (4038159/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2360938241/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2293421479/10000000000) := sin_encl2 _ (6915/2048) (iadd (-2360938241/10000000000) (-2293421479/10000000000) (imul_py (-581796717/2500000000) (-581793213/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33751373/10000000000) (33751373/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2360726101/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2330852089/10000000000) := imul_px (-2360726101/10000000000) (-2330852089/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-22904479/400000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-110022803/2000000000) := imul_px (-22904479/400000000) (-110022803/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3529085999/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2147767159/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1959117341/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6352228403/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3615805/1048576) := imul_nn (3608515/1048576) (3615805/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (7055/2048) (3645/1048576) (by norm_num) hx18
  have hc18 : (-1910829013/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4766663733/5000000000) := cos_encl2 _ (7055/2048) (isub (-1910829013/2000000000) (-4766663733/5000000000) (imul_py (-9543765097/10000000000) (-4771853717/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-162187/156250000) (162187/156250000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-754808599/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2952865369/10000000000) := sin_encl2 _ (7055/2048) (iadd (-754808599/2500000000) (-2952865369/10000000000) (imul_py (-373257363/1250000000) (-2986040861/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-8293873/2500000000) (8293873/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2251934879/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2221798113/10000000000) := imul_px (-2251934879/10000000000) (-2221798113/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-35582039/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-137636533/2000000000) := imul_px (-35582039/500000000) (-137636533/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-9948682437/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3880787077/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (7658559169/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (621459187/200000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230217/65536) := imul_nn (229751/65536) (230217/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7187/2048) (233/65536) (by norm_num) hx19
  have hc19 : (-9344400703/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9318782273/10000000000) := cos_encl2 _ (7187/2048) (isub (-9344400703/10000000000) (-9318782273/10000000000) (imul_py (-9331620977/10000000000) (-9331561999/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-6389863/5000000000) (6389863/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3627735073/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-445169871/1250000000) := sin_encl2 _ (7187/2048) (iadd (-3627735073/10000000000) (-445169871/1250000000) (imul_py (-179727919/500000000) (-3594535661/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-33176693/10000000000) (33176693/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1071877019/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1056712809/5000000000) := imul_px (-1071877019/5000000000) (-1056712809/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-208065021/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-50480491/625000000) := imul_px (-208065021/2500000000) (-50480491/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-344392483/156250000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-21517361003/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1862623537/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (15132635747/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1870027/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1873717/524288) := imul_nn (1870027/524288) (1873717/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (457/128) (1845/524288) (by norm_num) hx20
  have hc20 : (-22774039/25000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9080301351/10000000000) := cos_encl2 _ (457/128) (isub (-22774039/25000000) (-9080301351/10000000000) (imul_py (-4547493317/5000000000) (-9094930317/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-7314483/5000000000) (7314483/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2094537121/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1031259231/2500000000) := sin_encl2 _ (457/128) (iadd (-2094537121/5000000000) (-1031259231/2500000000) (imul_py (-2078534227/5000000000) (-519630339/1250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-8001447/2500000000) (8001447/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2036973307/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2006794369/10000000000) := imul_px (-2036973307/10000000000) (-2006794369/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-93670609/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-911654861/10000000000) := imul_px (-93670609/1000000000) (-911654861/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-24078092219/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5881038843/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14432635251/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29353616633/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1900447/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1904225/524288) := imul_nn (1900447/524288) (1904225/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7431/2048) (1889/524288) (by norm_num) hx21
  have hc21 : (-4427540271/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-137833001/156250000) := cos_encl2 _ (7431/2048) (isub (-4427540271/5000000000) (-137833001/156250000) (imul_py (-8838224987/10000000000) (-8838167619/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-3371111/2000000000) (3371111/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4710067887/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1161587399/2500000000) := sin_encl2 _ (7431/2048) (iadd (-4710067887/10000000000) (-1161587399/2500000000) (imul_py (-187128957/400000000) (-2339096779/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-15921981/5000000000) (15921981/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1932338219/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-380441881/2000000000) := imul_px (-1932338219/10000000000) (-380441881/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1027821729/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1001929173/10000000000) := imul_px (-1027821729/10000000000) (-1001929173/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-13005215219/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-25426364777/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27837448773/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1417584373/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3859045/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3867035/1048576) := imul_nn (3859045/1048576) (3867035/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7545/2048) (3995/1048576) (by norm_num) hx22
  have hc22 : (-8583930969/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4272264901/5000000000) := cos_encl2 _ (7545/2048) (isub (-8583930969/10000000000) (-4272264901/5000000000) (imul_py (-1712852293/2000000000) (-4282099653/5000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38417/19531250) (38417/19531250) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5195324801/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2565014437/5000000000) := sin_encl2 _ (7545/2048) (iadd (-5195324801/10000000000) (-2565014437/5000000000) (imul_py (-5162695573/10000000000) (-2581329051/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-8157307/2500000000) (8157307/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1830101527/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1799835149/10000000000) := imul_px (-1830101527/10000000000) (-1799835149/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1107647753/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1080598523/10000000000) := imul_px (-1107647753/10000000000) (-1080598523/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-5568106393/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13613099963/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (1336490051/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (27271088937/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (489303/131072) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (490281/131072) := imul_nn (489303/131072) (490281/131072) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7653/2048) (489/131072) (by norm_num) hx23
  have hc23 : (-1037643607/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4129627387/5000000000) := cos_encl2 _ (7653/2048) (isub (-1037643607/1250000000) (-4129627387/5000000000) (imul_py (-2070057657/2500000000) (-4140086501/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-5229557/2500000000) (5229557/2500000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-2818916039/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2788004859/5000000000) := sin_encl2 _ (7653/2048) (iadd (-2818916039/5000000000) (-2788004859/5000000000) (imul_py (-5606940409/10000000000) (-5606901387/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-30891669/10000000000) (30891669/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-346182099/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-850603923/5000000000) := imul_px (-346182099/2000000000) (-850603923/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1175570139/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1148523897/10000000000) := imul_px (-1175570139/10000000000) (-1148523897/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1478572123/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-7231851943/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (25554230881/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (326532063/125000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3975493/1048576) := imul_nn (3967675/1048576) (3975493/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7757/2048) (3909/1048576) (by norm_num) hx24
  have hc24 : (-8007393657/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-7962454007/10000000000) := cos_encl2 _ (7757/2048) (isub (-8007393657/10000000000) (-7962454007/10000000000) (imul_py (-319398063/400000000) (-7984896089/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-11221041/5000000000) (11221041/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-6049779527/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1497550821/2500000000) := sin_encl2 _ (7757/2048) (iadd (-6049779527/10000000000) (-1497550821/2500000000) (imul_py (-3010006161/5000000000) (-6019970489/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-5953441/2000000000) (5953441/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-8172517/50000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-80263773/500000000) := imul_px (-8172517/50000000) (-80263773/500000000) hp24 hc24 (by norm_num)
  have hi24 : (-1234906841/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-241531727/2000000000) := imul_px (-1234906841/10000000000) (-241531727/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (-1560297293/500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-954146351/312500000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (607983101/250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (4982981281/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (251165/65536) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (251683/65536) := imul_nn (251165/65536) (251683/65536) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7857/2048) (259/65536) (by norm_num) hx25
  have hc25 : (-3853454337/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7656242413/10000000000) := cos_encl2 _ (7857/2048) (isub (-3853454337/5000000000) (-7656242413/10000000000) (imul_py (-3840802769/5000000000) (-7681545549/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-790723/312500000) (790723/312500000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1286586109/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-796520591/1250000000) := sin_encl2 _ (7857/2048) (iadd (-1286586109/2000000000) (-796520591/1250000000) (imul_py (-6402572637/10000000000) (-1600630659/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-7589477/2500000000) (7589477/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-770691511/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-94507137/625000000) := imul_px (-770691511/5000000000) (-94507137/625000000) hp25 hc25 (by norm_num)
  have hi25 : (-1286587183/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-125850779/1000000000) := imul_px (-1286587183/10000000000) (-125850779/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (-16373664441/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-2002799839/625000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (23032736857/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (4731279723/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4067235/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4075613/1048576) := imul_nn (4067235/1048576) (4075613/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (497/128) (4189/1048576) (by norm_num) hx26
  have hc26 : (-1850857049/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3674711289/5000000000) := cos_encl2 _ (497/128) (isub (-1850857049/2500000000) (-3674711289/5000000000) (imul_py (-7376454819/10000000000) (-1475279191/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-26973377/10000000000) (26973377/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1695337697/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1680589973/2500000000) := sin_encl2 _ (497/128) (iadd (-1695337697/2500000000) (-1680589973/2500000000) (imul_py (-168797057/250000000) (-16879571/25000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-7367127/2500000000) (7367127/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1451932713/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1423111477/10000000000) := imul_px (-1451932713/10000000000) (-1423111477/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1329933213/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1301689679/10000000000) := imul_px (-1329933213/10000000000) (-1301689679/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-6839852319/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-33467908901/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5425700911/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2794338617/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4114233/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4122823/1048576) := imul_nn (4114233/1048576) (4122823/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2011/512) (4295/1048576) (by norm_num) hx27
  have hc27 : (-886849119/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7036763991/10000000000) := cos_encl2 _ (2011/512) (isub (-886849119/1250000000) (-7036763991/10000000000) (imul_py (-7065808109/10000000000) (-3532874417/5000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-28984843/10000000000) (28984843/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-7105265377/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-880915309/1250000000) := sin_encl2 _ (2011/512) (iadd (-7105265377/10000000000) (-880915309/1250000000) (imul_py (-3538161803/5000000000) (-7076264243/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-28941771/10000000000) (28941771/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1365394503/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-334225419/2500000000) := imul_px (-1365394503/10000000000) (-334225419/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-1367409923/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-669453831/5000000000) := imul_px (-1367409923/10000000000) (-669453831/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17782328049/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-34804810577/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (20335393721/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (10507900637/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (1039969/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1042079/262144) := imul_nn (1039969/262144) (1042079/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8133/2048) (1055/262144) (by norm_num) hx28
  have hc28 : (-3390702589/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6721976119/10000000000) := cos_encl2 _ (8133/2048) (isub (-3390702589/5000000000) (-6721976119/10000000000) (imul_py (-1687929497/2500000000) (-6751663309/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-2968719/1000000000) (2968719/1000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1850944381/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-734937313/1000000000) := sin_encl2 _ (8133/2048) (iadd (-1850944381/2500000000) (-734937313/1000000000) (imul_py (-7376605197/10000000000) (-7376545457/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-27172327/10000000000) (27172327/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-640783003/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-250781011/2000000000) := imul_px (-640783003/5000000000) (-250781011/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (-699591703/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1370938539/10000000000) := imul_px (-699591703/5000000000) (-1370938539/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-4605777763/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-2253669727/625000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3787242063/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (3928972547/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (131373/32768) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (131635/32768) := imul_nn (131373/32768) (131635/32768) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8219/2048) (131/32768) (by norm_num) hx29
  have hc29 : (-6466694639/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6405448529/10000000000) := cos_encl2 _ (8219/2048) (isub (-6466694639/10000000000) (-6405448529/10000000000) (imul_py (-6436097301/10000000000) (-6436045867/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-15298669/5000000000) (15298669/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-3839634373/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7627747087/10000000000) := sin_encl2 _ (8219/2048) (iadd (-3839634373/5000000000) (-7627747087/10000000000) (imul_py (-3826769249/5000000000) (-1530695467/2000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-3216281/1250000000) (3216281/1250000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1200835897/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-146739751/1250000000) := imul_px (-1200835897/10000000000) (-146739751/1250000000) hp29 hc29 (by norm_num)
  have hi29 : (-285201083/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-279585407/2000000000) := imul_px (-285201083/2000000000) (-279585407/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-38047058001/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-930815841/250000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (175102049/100000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (182469357/100000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4246261/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4254987/1048576) := imul_nn (4246261/1048576) (4254987/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4151/1024) (4363/1048576) (by norm_num) hx30
  have hc30 : (-307681207/500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6087762489/10000000000) := cos_encl2 _ (4151/1024) (isub (-307681207/500000000) (-6087762489/10000000000) (imul_py (-6120719807/10000000000) (-3060333411/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-32904333/10000000000) (32904333/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-396674407/500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7882484507/10000000000) := sin_encl2 _ (4151/1024) (iadd (-396674407/500000000) (-7882484507/10000000000) (imul_py (-988502569/1250000000) (-1581590419/2000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-6366897/2500000000) (6366897/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-140436727/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-137099757/1250000000) := imul_px (-140436727/1250000000) (-137099757/1250000000) hp30 hc30 (by norm_num)
  have hi30 : (-45264103/312500000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-710071533/5000000000) := imul_px (-45264103/312500000) (-710071533/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-39170551817/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-2395589481/625000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (4015438401/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (8413396317/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (2143599/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2147985/524288) := imul_nn (2143599/524288) (2147985/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4191/1024) (2193/524288) (by norm_num) hx31
  have hc31 : (-5841274539/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-721639873/1250000000) := cos_encl2 _ (4191/1024) (isub (-5841274539/10000000000) (-721639873/1250000000) (imul_py (-5807222163/10000000000) (-36294821/62500000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-4256547/1250000000) (4256547/1250000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8165308337/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4058328019/5000000000) := sin_encl2 _ (4191/1024) (iadd (-8165308337/10000000000) (-4058328019/5000000000) (imul_py (-8141017797/10000000000) (-4070473289/5000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-1214527/500000000) (1214527/500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1049124593/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-25576649/250000000) := imul_px (-1049124593/10000000000) (-25576649/250000000) hp31 hc31 (by norm_num)
  have hi31 : (-146653367/1000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-89898053/625000000) := imul_px (-146653367/1000000000) (-89898053/625000000) hp31 hs31 (by norm_num)
  have hS31 : (-4021967641/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-4919062207/1250000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (7297609967/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (7694211893/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4326663/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4335353/1048576) := imul_nn (4326663/1048576) (4335353/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8459/2048) (4345/1048576) (by norm_num) hx32
  have hc32 : (-2765860901/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5462445139/10000000000) := cos_encl2 _ (8459/2048) (isub (-2765860901/5000000000) (-5462445139/10000000000) (imul_py (-1374276767/2500000000) (-5497059873/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-17307367/5000000000) (17307367/5000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8376329421/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8330700813/10000000000) := sin_encl2 _ (8459/2048) (iadd (-8376329421/10000000000) (-8330700813/10000000000) (imul_py (-65262117/78125000) (-4176739629/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-4555689/2000000000) (4555689/2000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-39115209/400000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-238161837/2500000000) := imul_px (-39115209/400000000) (-238161837/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-370185233/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1452869519/10000000000) := imul_px (-370185233/2500000000) (-1452869519/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-8239511327/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-10076286251/2500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (6557239501/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (13935554267/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (2182485/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2186923/524288) := imul_nn (2182485/524288) (2186923/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4267/1024) (2219/524288) (by norm_num) hx33
  have hc33 : (-5223757337/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-2575671681/5000000000) := cos_encl2 _ (4267/1024) (isub (-5223757337/10000000000) (-2575671681/5000000000) (imul_py (-2593786791/5000000000) (-5187527117/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-7236751/2000000000) (7236751/2000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-857117111/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4263591347/5000000000) := sin_encl2 _ (4267/1024) (iadd (-857117111/1000000000) (-4263591347/5000000000) (imul_py (-8549215189/10000000000) (-1709827723/2000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-21955921/10000000000) (21955921/10000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-113667529/1250000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-884568561/10000000000) := imul_px (-113667529/1250000000) (-884568561/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1492050687/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-292850901/2000000000) := imul_px (-1492050687/10000000000) (-292850901/2000000000) hp33 hs33 (by norm_num)
  have hS33 : (-42106896867/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-8237942713/2000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (2324485663/2000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (6235649881/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2201189/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2205595/524288) := imul_nn (2201189/524288) (2205595/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8607/2048) (2203/524288) (by norm_num) hx34
  have hc34 : (-2458143517/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2421445141/5000000000) := cos_encl2 _ (8607/2048) (isub (-2458143517/5000000000) (-2421445141/5000000000) (imul_py (-4879610197/10000000000) (-4879567119/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-36676837/10000000000) (36676837/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-273411181/312500000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8708073573/10000000000) := sin_encl2 _ (8607/2048) (iadd (-273411181/312500000) (-8708073573/10000000000) (imul_py (-8728654211/10000000000) (-4364288577/5000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-20503581/10000000000) (20503581/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-421568457/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-163837167/2000000000) := imul_px (-421568457/5000000000) (-163837167/2000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1500469327/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1472990323/10000000000) := imul_px (-1500469327/10000000000) (-1472990323/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42950033781/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-210044497/50000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (2530489747/2500000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (10998309439/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (554839/131072) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (555945/131072) := imul_nn (554839/131072) (555945/131072) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4339/1024) (553/131072) (by norm_num) hx35
  have hc35 : (-144114131/312500000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-453657523/1000000000) := cos_encl2 _ (4339/1024) (isub (-144114131/312500000) (-453657523/1000000000) (imul_py (-4574134067/10000000000) (-914818671/2000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-60029/16000000) (60029/16000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-4455920103/5000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8873164009/10000000000) := sin_encl2 _ (4339/1024) (iadd (-4455920103/5000000000) (-8873164009/10000000000) (imul_py (-8892541681/10000000000) (-4446231267/5000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-771941/400000000) (771941/400000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-779512293/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-756244411/10000000000) := imul_px (-779512293/10000000000) (-756244411/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-376594369/2500000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1848939/12500000) := imul_px (-376594369/2500000000) (-1848939/12500000) hp35 hs35 (by norm_num)
  have hS35 : (-21864773037/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-42765143811/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (1076947689/1250000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (9519158239/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have e1 := imul_nx (10607760281/5000000000) (21864773037/10000000000) hM hS35 (by norm_num)
  have e2 := imul_nn (10257926737/10000000000) (5678029153/5000000000) hT hI35 (by norm_num)
  have e3 := icmul (-5456586051/2000000000) (-5293710877/2000000000) (((35:ℕ)):ℝ) (by positivity) hr35 (by norm_num)
  have hPR : (1047629261/2500000000) ≤ PRe 35 σ t ∧ PRe 35 σ t ≤ (3376138479/5000000000) := iadd (1047629261/2500000000) (3376138479/5000000000) (iadd (31473447299/10000000000) (33220831343/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-26083990959/5000000000) (-50917249349/10000000000) hT hS35 (by norm_num)
  have f2 := imul_py (-59494739/125000000) (-213706807/500000000) hM hI35 (by norm_num)
  have f3 := icmul (-2636160583/500000000) (-12942573/2500000) (((35:ℕ)):ℝ) (by positivity) hi35 (by norm_num)
  have hPI : (1938223111/5000000000) ≤ PIm 35 σ t ∧ PIm 35 σ t ≤ (6565541431/10000000000) := isub (1938223111/5000000000) (6565541431/10000000000) (isub (-23946922889/5000000000) (-46157670229/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1047629261/2500000000)^2 ≤ PRe 35 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1938223111/5000000000)^2 ≤ PIm 35 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 35 σ t (1/2) (129/256) (1527/1280) (1417935/8388608) (1047629261/2500000000) (1938223111/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp35.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (1527/1280) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨35, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1527/1280) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (866905/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (866905/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1695/2048) (935/1048576) (by norm_num) hx2
  have hc2 : (3379804827/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6772743919/10000000000) := cos_encl2 _ (1695/2048) (isub (3379804827/5000000000) (6772743919/10000000000) (imul_nn (6766175441/10000000000) (1691544533/2500000000) pt102.1 hd2.1 (by norm_num)) (imul_px (-6565787/10000000000) (6565787/10000000000) pt102.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (294292307/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (736937721/1000000000) := sin_encl2 _ (1695/2048) (iadd (294292307/400000000) (736937721/1000000000) (imul_nn (3681670489/5000000000) (7363343907/10000000000) pt102.2 hd2.1 (by norm_num)) (imul_px (-6033303/10000000000) (6033303/10000000000) pt102.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2383420289/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2394527141/5000000000) := imul_nn (2383420289/5000000000) (2394527141/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2594167013/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5210937827/10000000000) := imul_nn (2594167013/5000000000) (5210937827/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7383420289/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7394527141/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2594167013/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5210937827/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (687137/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (688607/524288) := imul_nn (687137/524288) (688607/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2687/2048) (735/524288) (by norm_num) hx3
  have hc3 : (2545503477/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2572610401/10000000000) := cos_encl2 _ (2687/2048) (isub (2545503477/10000000000) (2572610401/10000000000) (imul_nn (2559055681/10000000000) (2559058197/10000000000) pt103.1 hd3.1 (by norm_num)) (imul_px (-3388051/2500000000) (3388051/2500000000) pt103.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2415855033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9670604727/10000000000) := sin_encl2 _ (2687/2048) (iadd (2415855033/2500000000) (9670604727/10000000000) (imul_nn (9667007679/10000000000) (483350859/500000000) pt103.2 hd3.1 (by norm_num)) (imul_px (-3587547/10000000000) (3587547/10000000000) pt103.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1463353283/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1485297741/10000000000) := imul_nn (1463353283/10000000000) (1485297741/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1388821279/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (43619749/78125000) := imul_nn (1388821279/2500000000) (43619749/78125000) hp3 hs3 (by norm_num)
  have hS3 : (16230193861/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16274352023/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5371809571/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10794265699/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1733811/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1737549/1048576) := imul_nn (1733811/1048576) (1737549/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1695/1024) (1869/1048576) (by norm_num) hx4
  have hc4 : (-861527309/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-165200949/2000000000) := cos_encl2 _ (1695/1024) (isub (-861527309/10000000000) (-165200949/2000000000) (imul_py (-421883349/5000000000) (-210941339/2500000000) pt104.1 hd4.1 (by norm_num)) (imul_px (-17760611/10000000000) (17760611/10000000000) pt104.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9962819529/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9965843249/10000000000) := sin_encl2 _ (1695/1024) (iadd (9962819529/10000000000) (9965843249/10000000000) (imul_nn (4982161737/5000000000) (1245542413/1250000000) pt104.2 hd4.1 (by norm_num)) (imul_nx (-300789/2000000000) (300789/2000000000) pt104.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-215381879/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-410771789/10000000000) := imul_px (-215381879/5000000000) (-410771789/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (619313211/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4982922813/10000000000) := imul_nn (619313211/1250000000) (4982922813/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15799430103/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7931790117/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1569812483/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (493037141/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2013233/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2013233/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (123/64) (1999/1048576) (by norm_num) hx5
  have hc5 : (-3457009933/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-427650187/1250000000) := cos_encl2 _ (123/64) (isub (-3457009933/10000000000) (-427650187/1250000000) (imul_py (-85977721/250000000) (-3439102589/10000000000) pt105.1 hd5.1 (by norm_num)) (imul_px (-17901093/10000000000) (17901093/10000000000) pt105.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9383449553/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4698289609/5000000000) := sin_encl2 _ (123/64) (iadd (9383449553/10000000000) (4698289609/5000000000) (imul_nn (9390005853/10000000000) (4695011459/5000000000) pt105.2 hd5.1 (by norm_num)) (imul_nx (-65563/100000000) (65563/100000000) pt105.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-773011221/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1520418489/10000000000) := imul_px (-773011221/5000000000) (-1520418489/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1042526303/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (525284951/1250000000) := imul_nn (1042526303/2500000000) (525284951/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (14253407661/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2868632349/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9934115021/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (499486703/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (35021/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (35091/16384) := imul_nn (35021/16384) (35091/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2191/1024) (35/16384) (by norm_num) hx6
  have hc6 : (-540465101/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2684321193/5000000000) := cos_encl2 _ (2191/1024) (isub (-540465101/1000000000) (-2684321193/5000000000) (imul_py (-1346663211/2500000000) (-673330069/1250000000) pt106.1 hd6.1 (by norm_num)) (imul_px (-8999083/5000000000) (8999083/5000000000) pt106.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (336546889/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1687341143/2000000000) := sin_encl2 _ (2191/1024) (iadd (336546889/400000000) (1687341143/2000000000) (imul_nn (8425179357/10000000000) (8425198583/10000000000) pt106.2 hd6.1 (by norm_num)) (imul_nx (-2876783/2500000000) (2876783/2500000000) pt106.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-110322013/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-435290333/2000000000) := imul_px (-110322013/500000000) (-435290333/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (682181811/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3444271817/10000000000) := imul_nn (682181811/2000000000) (3444271817/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12046967401/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (38020969/31250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23279139097/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23423739937/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1217087/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219521/524288) := imul_nn (1217087/524288) (1219521/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4759/2048) (1217/524288) (by norm_num) hx7
  have hc7 : (-6854764799/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3410435407/5000000000) := cos_encl2 _ (4759/2048) (isub (-6854764799/10000000000) (-3410435407/5000000000) (imul_py (-3418913509/5000000000) (-1367561719/2000000000) pt107.1 hd7.1 (by norm_num)) (imul_px (-16937781/10000000000) (16937781/10000000000) pt107.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820241263/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3656364617/5000000000) := sin_encl2 _ (4759/2048) (iadd (1820241263/2500000000) (3656364617/5000000000) (imul_nn (7296837313/10000000000) (7296856973/10000000000) pt107.2 hd7.1 (by norm_num)) (imul_nx (-15872261/10000000000) (15872261/10000000000) pt107.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-161928659/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1279261899/5000000000) := imul_px (-161928659/625000000) (-1279261899/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2731106169/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (10796691/39062500) := imul_nn (2731106169/10000000000) (10796691/39062500) hp7 hs7 (by norm_num)
  have hS7 : (9456108857/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4804093141/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13005122633/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26187692833/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2600717/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2600717/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5085/2048) (2803/1048576) (by norm_num) hx8
  have hc8 : (-7924354979/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7891603341/10000000000) := cos_encl2 _ (5085/2048) (isub (-7924354979/10000000000) (-7891603341/10000000000) (imul_py (-988499161/1250000000) (-988495629/1250000000) pt108.1 hd8.1 (by norm_num)) (imul_px (-16361691/10000000000) (16361691/10000000000) pt108.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6141894279/10000000000) := sin_encl2 _ (5085/2048) (iadd (6099593917/10000000000) (6141894279/10000000000) (imul_nn (6120733163/10000000000) (6120755033/10000000000) pt108.2 hd8.1 (by norm_num)) (imul_nx (-10569623/5000000000) (10569623/5000000000) pt108.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-350210463/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2767530421/10000000000) := imul_px (-350210463/1250000000) (-2767530421/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (267385647/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1085744213/5000000000) := imul_nn (267385647/1250000000) (1085744213/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (6654425153/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6840655861/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14074665221/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28359181259/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (687137/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (688607/262144) := imul_nn (687137/262144) (688607/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2687/1024) (735/262144) (by norm_num) hx9
  have hc9 : (-435205829/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4338168859/5000000000) := cos_encl2 _ (2687/1024) (isub (-435205829/500000000) (-4338168859/5000000000) (imul_py (-8690244229/10000000000) (-8690210069/10000000000) pt109.1 hd9.1 (by norm_num)) (imul_px (-13872351/10000000000) (13872351/10000000000) pt109.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4923306733/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (124301441/250000000) := sin_encl2 _ (2687/1024) (iadd (4923306733/10000000000) (124301441/250000000) (imul_nn (2473836231/5000000000) (4947691911/10000000000) pt109.2 hd9.1 (by norm_num)) (imul_nx (-24365729/10000000000) (24365729/10000000000) pt109.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2901373577/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2867394697/10000000000) := imul_px (-2901373577/10000000000) (-2867394697/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1627076317/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1657353337/10000000000) := imul_nn (1627076317/10000000000) (1657353337/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (469131447/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (993315291/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29776406759/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7504133649/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2880139/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886005/1048576) := imul_nn (2880139/1048576) (2886005/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5631/2048) (2933/1048576) (by norm_num) hx10
  have hc10 : (-9251847271/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2307608697/2500000000) := cos_encl2 _ (5631/2048) (isub (-9251847271/10000000000) (-2307608697/2500000000) (imul_py (-4620579553/5000000000) (-9241122953/10000000000) pt110.1 hd10.1 (by norm_num)) (imul_px (-2137633/2000000000) (2137633/2000000000) pt110.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3795259017/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (769394271/2000000000) := sin_encl2 _ (5631/2048) (iadd (3795259017/10000000000) (769394271/2000000000) (imul_nn (3821107711/10000000000) (3821122661/10000000000) pt110.2 hd10.1 (by norm_num)) (imul_nx (-12924347/5000000000) (12924347/5000000000) pt110.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1462846177/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2892782229/10000000000) := imul_px (-1462846177/5000000000) (-2892782229/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (7433871/62500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1216519723/10000000000) := imul_nn (7433871/62500000) (1216519723/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (413679611/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (216095787/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30965826119/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31233054319/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2999271/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3005465/1048576) := imul_nn (2999271/1048576) (3005465/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (733/256) (3097/1048576) (by norm_num) hx11
  have hc11 : (-4811660757/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1200881371/1250000000) := cos_encl2 _ (733/256) (isub (-4811660757/5000000000) (-1200881371/1250000000) (imul_py (-9615207211/10000000000) (-9615165271/10000000000) pt111.1 hd11.1 (by norm_num)) (imul_px (-8114303/10000000000) (8114303/10000000000) pt111.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (108756537/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2775723003/10000000000) := sin_encl2 _ (733/256) (iadd (108756537/400000000) (2775723003/10000000000) (imul_nn (1373656111/5000000000) (1373662103/5000000000) pt111.2 hd11.1 (by norm_num)) (imul_nx (-28398797/10000000000) (28398797/10000000000) pt111.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2901541783/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1434814087/5000000000) := imul_px (-2901541783/10000000000) (-1434814087/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (40607001/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (418456157/5000000000) := imul_nn (40607001/500000000) (418456157/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-2074182561/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1789149239/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31777966139/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32069966633/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3108325/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3108325/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6077/2048) (3099/1048576) (by norm_num) hx12
  have hc12 : (-9853594233/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4921650109/5000000000) := cos_encl2 _ (6077/2048) (isub (-9853594233/10000000000) (-4921650109/5000000000) (imul_py (-2462117183/2500000000) (-9848425719/10000000000) pt112.1 hd12.1 (by norm_num)) (imul_px (-5125501/10000000000) (5125501/10000000000) pt112.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4262869/25000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (440842057/2500000000) := sin_encl2 _ (6077/2048) (iadd (4262869/25000000) (440842057/2500000000) (imul_nn (867127063/5000000000) (867130851/5000000000) pt112.2 hd12.1 (by norm_num)) (imul_nx (-14553263/5000000000) (14553263/5000000000) pt112.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2844489353/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1407033159/5000000000) := imul_px (-2844489353/10000000000) (-1407033159/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (243739311/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (509040867/10000000000) := imul_nn (243739311/5000000000) (509040867/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2459335957/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-4603215557/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32265444761/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (13031603/4000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1604271/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607505/524288) := imul_nn (1604271/524288) (1607505/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6273/2048) (1617/524288) (by norm_num) hx13
  have hc13 : (-4985772237/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2491663361/2500000000) := cos_encl2 _ (6273/2048) (isub (-4985772237/5000000000) (-2491663361/2500000000) (imul_py (-9969122667/10000000000) (-9969075251/10000000000) pt113.1 hd13.1 (by norm_num)) (imul_px (-2421807/10000000000) (2421807/10000000000) pt113.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (754484193/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (815981123/10000000000) := sin_encl2 _ (6273/2048) (iadd (754484193/10000000000) (815981123/10000000000) (imul_nn (78523079/1000000000) (392617263/5000000000) pt113.2 hd13.1 (by norm_num)) (imul_nx (-30746597/10000000000) (30746597/10000000000) pt113.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1382805161/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2736693027/10000000000) := imul_px (-1382805161/5000000000) (-2736693027/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (207170003/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (113156283/5000000000) := imul_nn (207170003/10000000000) (113156283/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1921070559/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-917488573/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8118153691/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16402660033/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (825291/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (826933/262144) := imul_nn (825291/262144) (826933/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3227/1024) (821/262144) (by norm_num) hx14
  have hc14 : (-4999914209/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4999583567/5000000000) := cos_encl2 _ (3227/1024) (isub (-4999914209/5000000000) (-4999583567/5000000000) (imul_py (-9999522297/10000000000) (-1999894651/2000000000) pt114.1 hd14.1 (by norm_num)) (imul_nx (-306121/10000000000) (306121/10000000000) pt114.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-16132619/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-66426133/10000000000) := sin_encl2 _ (3227/1024) (iadd (-16132619/1250000000) (-66426133/10000000000) (imul_py (-97743783/10000000000) (-48871651/5000000000) pt114.2 hd14.1 (by norm_num)) (imul_nx (-31317169/10000000000) (31317169/10000000000) pt114.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1336284001/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2644980777/10000000000) := imul_px (-1336284001/5000000000) (-2644980777/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-34493009/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-17571047/10000000000) := imul_px (-34493009/10000000000) (-17571047/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5178425119/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9984889361/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6487624351/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32787749019/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3387549/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3394403/1048576) := imul_nn (3387549/1048576) (3394403/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6623/2048) (3427/1048576) (by norm_num) hx15
  have hc15 : (-4980225683/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9954373959/10000000000) := cos_encl2 _ (6623/2048) (isub (-4980225683/5000000000) (-9954373959/10000000000) (imul_py (-9957439253/10000000000) (-1244673259/1250000000) pt115.1 hd15.1 (by norm_num)) (imul_nx (-3012113/10000000000) (3012113/10000000000) pt115.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-954174233/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-889082667/10000000000) := sin_encl2 _ (6623/2048) (iadd (-954174233/10000000000) (-889082667/10000000000) (imul_py (-14400483/156250000) (-230406497/2500000000) pt115.2 hd15.1 (by norm_num)) (imul_nx (-32543321/10000000000) (32543321/10000000000) pt115.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2571778943/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1271580883/5000000000) := imul_px (-2571778943/10000000000) (-1271580883/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-61591717/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-113572237/5000000000) := imul_px (-61591717/2500000000) (-113572237/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-12928629181/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-12528051127/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32191754887/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6512120909/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1734141/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1737731/524288) := imul_nn (1734141/524288) (1737731/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6781/2048) (1795/524288) (by norm_num) hx16
  have hc16 : (-9862562793/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9850958087/10000000000) := cos_encl2 _ (6781/2048) (isub (-9862562793/10000000000) (-9850958087/10000000000) (imul_py (-394271573/400000000) (-1971346311/2000000000) pt116.1 hd16.1 (by norm_num)) (imul_nx (-1443367/2500000000) (1443367/2500000000) pt116.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1720075219/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-206571517/1250000000) := sin_encl2 _ (6781/2048) (iadd (-1720075219/10000000000) (-206571517/1250000000) (imul_py (-84316431/500000000) (-337263747/2000000000) pt116.2 hd16.1 (by norm_num)) (imul_nx (-33746599/10000000000) (33746599/10000000000) pt116.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1232820937/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1218104871/5000000000) := imul_px (-1232820937/5000000000) (-1218104871/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-43001901/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-25543279/625000000) := imul_px (-43001901/1000000000) (-25543279/625000000) hp16 hs16 (by norm_num)
  have hS16 : (-3078854211/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-14964260869/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31761735877/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32151912081/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1772059/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775589/524288) := imul_nn (1772059/524288) (1775589/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6929/2048) (1765/524288) (by norm_num) hx17
  have hc17 : (-9717363349/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701192263/10000000000) := cos_encl2 _ (6929/2048) (isub (-9717363349/10000000000) (-9701192263/10000000000) (imul_py (-2427326329/2500000000) (-1213656287/1250000000) pt117.1 hd17.1 (by norm_num)) (imul_nx (-8058033/10000000000) (8058033/10000000000) pt117.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2426300571/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-590228707/2500000000) := sin_encl2 _ (6929/2048) (iadd (-2426300571/10000000000) (-590228707/2500000000) (imul_py (-1196807241/5000000000) (-2393600917/10000000000) pt117.2 hd17.1 (by norm_num)) (imul_nx (-32686089/10000000000) (32686089/10000000000) pt117.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1178404101/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2326986939/10000000000) := imul_px (-1178404101/5000000000) (-2326986939/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-294232339/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-28315169/500000000) := imul_px (-294232339/5000000000) (-28315169/500000000) hp17 hs17 (by norm_num)
  have hS17 : (-17751079257/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-270175747/156250000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31173271199/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31585608701/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3615619/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3623037/1048576) := imul_nn (3615619/1048576) (3623037/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (7069/2048) (3709/1048576) (by norm_num) hx18
  have hc18 : (-148967539/156250000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4756138719/5000000000) := cos_encl2 _ (7069/2048) (isub (-148967539/156250000) (-4756138719/5000000000) (imul_py (-1904625951/2000000000) (-9523070179/10000000000) pt118.1 hd18.1 (by norm_num)) (imul_nx (-10792741/10000000000) (10792741/10000000000) pt118.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1542457107/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3017525113/10000000000) := sin_encl2 _ (7069/2048) (iadd (-1542457107/5000000000) (-3017525113/10000000000) (imul_py (-381403651/1250000000) (-3051210119/10000000000) pt118.2 hd18.1 (by norm_num)) (imul_nx (-16842503/5000000000) (16842503/5000000000) pt118.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2247168371/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-55422307/250000000) := imul_px (-2247168371/10000000000) (-55422307/250000000) hp18 hc18 (by norm_num)
  have hi18 : (-72712167/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-703251999/10000000000) := imul_px (-72712167/1000000000) (-703251999/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4999561907/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-2438517511/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30446149529/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15441178351/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (920813/262144) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (922643/262144) := imul_nn (920813/262144) (922643/262144) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7201/2048) (915/262144) (by norm_num) hx19
  have hc19 : (-4659799971/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9294005283/10000000000) := cos_encl2 _ (7201/2048) (isub (-4659799971/5000000000) (-9294005283/10000000000) (imul_py (-116335387/125000000) (-1861354853/2000000000) pt119.1 hd19.1 (by norm_num)) (imul_nx (-6384491/5000000000) (6384491/5000000000) pt119.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-738149857/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3625756979/10000000000) := sin_encl2 _ (7201/2048) (iadd (-738149857/2000000000) (-3625756979/10000000000) (imul_py (-146330571/400000000) (-3658241989/10000000000) pt119.2 hd19.1 (by norm_num)) (imul_nx (-3248501/1000000000) (3248501/1000000000) pt119.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2138064349/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1053903197/5000000000) := imul_px (-2138064349/10000000000) (-1053903197/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-423358273/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-205573203/2500000000) := imul_px (-423358273/5000000000) (-205573203/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-22136311977/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10807973241/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29599432983/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3006006389/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3747045/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3747045/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3663/1024) (3867/1048576) (by norm_num) hx20
  have hc20 : (-9081916497/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9050735633/10000000000) := cos_encl2 _ (3663/1024) (isub (-9081916497/10000000000) (-9050735633/10000000000) (imul_py (-2266589223/2500000000) (-4533147619/5000000000) pt120.1 hd20.1 (by norm_num)) (imul_nx (-3111921/2000000000) (3111921/2000000000) pt120.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1063144761/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2092839733/5000000000) := sin_encl2 _ (3663/1024) (iadd (-1063144761/2500000000) (-2092839733/5000000000) (imul_py (-4219143601/10000000000) (-4219114909/10000000000) pt120.2 hd20.1 (by norm_num)) (imul_nx (-33435443/10000000000) (33435443/10000000000) pt120.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-406155919/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-200026019/1000000000) := imul_px (-406155919/2000000000) (-200026019/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-190181241/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-462528591/5000000000) := imul_px (-190181241/2000000000) (-462528591/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-6041772893/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1476012917/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14324263389/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7283751677/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3808449/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3816255/1048576) := imul_nn (3808449/1048576) (3816255/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3723/1024) (3903/1048576) (by norm_num) hx21
  have hc21 : (-4410688811/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2196502297/2500000000) := cos_encl2 _ (3723/1024) (isub (-4410688811/5000000000) (-2196502297/2500000000) (imul_py (-8803723899/10000000000) (-8803662911/10000000000) pt121.1 hd21.1 (by norm_num)) (imul_nx (-17653723/10000000000) (17653723/10000000000) pt121.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2387800051/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4710028963/10000000000) := sin_encl2 _ (3723/1024) (iadd (-2387800051/5000000000) (-4710028963/10000000000) (imul_py (-4742830961/10000000000) (-592849763/1250000000) pt121.2 hd21.1 (by norm_num)) (imul_nx (-32769141/10000000000) (32769141/10000000000) pt121.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-962491817/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-947298383/5000000000) := imul_px (-962491817/5000000000) (-947298383/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-26053051/250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1015660859/10000000000) := imul_px (-26053051/250000000) (-1015660859/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-13046037603/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-12755401719/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13803202369/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28119345849/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3866177/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3866177/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7559/2048) (4031/1048576) (by norm_num) hx22
  have hc22 : (-4274420559/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2127158851/2500000000) := cos_encl2 _ (7559/2048) (isub (-4274420559/5000000000) (-2127158851/2500000000) (imul_py (-2132192443/2500000000) (-34114827/40000000) pt122.1 hd22.1 (by norm_num)) (imul_nx (-10035673/5000000000) (10035673/5000000000) pt122.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-2626953033/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5188293847/10000000000) := sin_encl2 _ (7559/2048) (iadd (-2626953033/5000000000) (-5188293847/10000000000) (imul_py (-5221119247/10000000000) (-2610540333/5000000000) pt122.2 hd22.1 (by norm_num)) (imul_nx (-32786819/10000000000) (32786819/10000000000) pt122.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-91131017/500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-112017143/625000000) := imul_px (-91131017/500000000) (-112017143/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-112013733/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1092871561/10000000000) := imul_px (-112013733/1000000000) (-1092871561/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-13957347773/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13651538863/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (1655391713/625000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1689154643/625000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (1961039/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1964977/524288) := imul_nn (1961039/524288) (1964977/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1917/512) (1969/524288) (by norm_num) hx23
  have hc23 : (-4130113447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2054399973/2500000000) := cos_encl2 _ (1917/512) (isub (-4130113447/5000000000) (-2054399973/2500000000) (imul_py (-1647788489/2000000000) (-8238884341/10000000000) pt123.1 hd23.1 (by norm_num)) (imul_nx (-21284449/10000000000) (21284449/10000000000) pt123.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5698377619/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-352278363/625000000) := sin_encl2 _ (1917/512) (iadd (-5698377619/10000000000) (-352278363/625000000) (imul_py (-2833717849/5000000000) (-5667395729/10000000000) pt123.2 hd23.1 (by norm_num)) (imul_nx (-30941921/10000000000) (30941921/10000000000) pt123.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1722377669/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-846313971/5000000000) := imul_px (-1722377669/10000000000) (-846313971/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-594097383/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-580486963/5000000000) := imul_px (-594097383/5000000000) (-580486963/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-5927414643/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-7248926417/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12649036321/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (12932750181/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3975231/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3983297/1048576) := imul_nn (3975231/1048576) (3983297/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1943/512) (4033/1048576) (by norm_num) hx24
  have hc24 : (-7964024207/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-3958604439/5000000000) := cos_encl2 _ (1943/512) (isub (-7964024207/10000000000) (-3958604439/5000000000) (imul_py (-794064591/1000000000) (-317623487/400000000) pt124.1 hd24.1 (by norm_num)) (imul_nx (-23378297/10000000000) (23378297/10000000000) pt124.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-3054437463/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4724803/7812500) := sin_encl2 _ (1943/512) (iadd (-3054437463/5000000000) (-4724803/7812500) (imul_py (-6078333863/10000000000) (-6078288903/10000000000) pt124.2 hd24.1 (by norm_num)) (imul_nx (-30541063/10000000000) (30541063/10000000000) pt124.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1625650643/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-399038447/2500000000) := imul_px (-1625650643/10000000000) (-399038447/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (-1246969647/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-60962997/500000000) := imul_px (-1246969647/10000000000) (-60962997/500000000) hp24 hs24 (by norm_num)
  have hS24 : (-15631361929/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-119499451/39062500) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (4810220599/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (12323120211/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (2013233/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (2017231/524288) := imul_nn (2013233/524288) (2017231/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (123/32) (1999/524288) (by norm_num) hx25
  have hc25 : (-7659131601/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7609825063/10000000000) := cos_encl2 _ (123/32) (isub (-7659131601/10000000000) (-7609825063/10000000000) (imul_py (-7634506079/10000000000) (-1526890117/2000000000) pt125.1 hd25.1 (by norm_num)) (imul_nx (-12312761/5000000000) (12312761/5000000000) pt125.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1621942733/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6429506449/10000000000) := sin_encl2 _ (123/32) (iadd (-1621942733/2500000000) (-6429506449/10000000000) (imul_py (-1614665541/2500000000) (-6458615217/10000000000) pt125.2 hd25.1 (by norm_num)) (imul_nx (-909649/312500000) (909649/312500000) pt125.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1531827599/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1502946727/10000000000) := imul_px (-1531827599/10000000000) (-1502946727/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-129755527/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1269832827/10000000000) := imul_px (-129755527/1000000000) (-1269832827/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-32794551457/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-32094806183/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (910141909/400000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (4675281519/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4075611/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4083621/1048576) := imul_nn (4075611/1048576) (4083621/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (249/64) (4005/1048576) (by norm_num) hx26
  have hc26 : (-7349489069/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7297419841/10000000000) := cos_encl2 _ (249/64) (isub (-7349489069/10000000000) (-7297419841/10000000000) (imul_py (-1464696233/2000000000) (-1464685549/2000000000) pt126.1 hd26.1 (by norm_num)) (imul_nx (-812747/312500000) (812747/312500000) pt126.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3418637991/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3390641371/5000000000) := sin_encl2 _ (249/64) (iadd (-3418637991/5000000000) (-3390641371/5000000000) (imul_py (-6809304197/10000000000) (-6809254527/10000000000) pt126.2 hd26.1 (by norm_num)) (imul_nx (-5594357/2000000000) (5594357/2000000000) pt126.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1441354373/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-353260471/2500000000) := imul_px (-1441354373/10000000000) (-353260471/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-670450527/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1313099253/10000000000) := imul_px (-670450527/5000000000) (-1313099253/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-3423590583/1000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-33507848067/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21412646671/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (11031654171/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4122517/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4130923/1048576) := imul_nn (4122517/1048576) (4130923/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2015/512) (4203/1048576) (by norm_num) hx27
  have hc27 : (-7038893639/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-698166857/1000000000) := cos_encl2 _ (2015/512) (isub (-7038893639/10000000000) (-698166857/1000000000) (imul_py (-7010309263/10000000000) (-3505126473/5000000000) pt127.1 hd27.1 (by norm_num)) (imul_nx (-3573047/1250000000) (3573047/1250000000) pt127.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3579704047/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1420630411/2000000000) := sin_encl2 _ (2015/512) (iadd (-3579704047/5000000000) (-1420630411/2000000000) (imul_py (-7131308719/10000000000) (-713125143/1000000000) pt127.2 hd27.1 (by norm_num)) (imul_nx (-44959/16000000) (44959/16000000) pt127.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-338659167/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1326434199/10000000000) := imul_px (-338659167/2500000000) (-1326434199/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-688914851/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-67475731/500000000) := imul_px (-688914851/5000000000) (-67475731/500000000) hp27 hs27 (by norm_num)
  have hS27 : (-17795271249/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-17417141133/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (20034816969/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (10356896861/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (2084035/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2088253/524288) := imul_nn (2084035/524288) (2088253/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8149/2048) (2109/524288) (by norm_num) hx28
  have hc28 : (-1680941799/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6663944247/10000000000) := cos_encl2 _ (8149/2048) (isub (-1680941799/2500000000) (-6663944247/10000000000) (imul_py (-6693882801/10000000000) (-3346914321/5000000000) pt128.1 hd28.1 (by norm_num)) (imul_nx (-5976879/2000000000) (5976879/2000000000) pt128.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-58250423/78125000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-462633777/625000000) := sin_encl2 _ (8149/2048) (iadd (-58250423/78125000) (-462633777/625000000) (imul_py (-3714563671/5000000000) (-3714533617/5000000000) pt128.2 hd28.1 (by norm_num)) (imul_nx (-13463401/5000000000) (13463401/5000000000) pt128.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-317668361/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1243079897/10000000000) := imul_px (-317668361/2500000000) (-1243079897/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-281812553/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-276156331/2000000000) := imul_px (-281812553/2000000000) (-276156331/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (-18430607971/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-36077362163/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4656438551/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (19333012067/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (526519/131072) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (527561/131072) := imul_nn (526519/131072) (527561/131072) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8235/2048) (521/131072) (by norm_num) hx29
  have hc29 : (-256269173/400000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1586359189/2500000000) := cos_encl2 _ (8235/2048) (isub (-256269173/400000000) (-1586359189/2500000000) (imul_py (-6376108227/10000000000) (-3188028927/5000000000) pt129.1 hd29.1 (by norm_num)) (imul_nx (-15310549/5000000000) (15310549/5000000000) pt129.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1932232729/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1919545271/2500000000) := sin_encl2 _ (8235/2048) (iadd (-1932232729/2500000000) (-1919545271/2500000000) (imul_py (-770358643/1000000000) (-770352557/1000000000) pt129.2 hd29.1 (by norm_num)) (imul_nx (-12672243/5000000000) (12672243/5000000000) pt129.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-118970061/1000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1162919731/10000000000) := imul_px (-118970061/1000000000) (-1162919731/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-287045491/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-703585003/5000000000) := imul_px (-287045491/2000000000) (-703585003/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-4756364569/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-18620140947/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (17190526749/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (17925842061/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (1063655/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1065753/262144) := imul_nn (1063655/262144) (1065753/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4159/1024) (1049/262144) (by norm_num) hx30
  have hc30 : (-6090587493/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-602686847/1000000000) := cos_encl2 _ (4159/1024) (isub (-6090587493/10000000000) (-602686847/1000000000) (imul_py (-6058752237/10000000000) (-3029351863/5000000000) pt130.1 hd30.1 (by norm_num)) (imul_nx (-3979407/1250000000) (3979407/1250000000) pt130.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3989920833/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-158625767/200000000) := sin_encl2 _ (4159/1024) (iadd (-3989920833/5000000000) (-158625767/200000000) (imul_py (-7955596857/10000000000) (-7955533159/10000000000) pt130.2 hd30.1 (by norm_num)) (imul_nx (-24244809/10000000000) (24244809/10000000000) pt130.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-555992471/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-542913561/5000000000) := imul_px (-555992471/5000000000) (-542913561/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-72845713/500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1428935781/10000000000) := imul_px (-72845713/500000000) (-1428935781/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-19581450747/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-4790763627/1250000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (15733612489/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (412422657/250000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (2147737/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2152039/524288) := imul_nn (2147737/524288) (2152039/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4199/1024) (2151/524288) (by norm_num) hx31
  have hc31 : (-1444257303/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5709810223/10000000000) := cos_encl2 _ (4199/1024) (isub (-1444257303/2500000000) (-5709810223/10000000000) (imul_py (-5743443887/10000000000) (-1435848887/2500000000) pt131.1 hd31.1 (by norm_num)) (imul_nx (-1343413/400000000) (1343413/400000000) pt131.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-4104850741/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8162505251/10000000000) := sin_encl2 _ (4199/1024) (iadd (-4104850741/5000000000) (-8162505251/10000000000) (imul_py (-1637227563/2000000000) (-4093034459/5000000000) pt131.2 hd31.1 (by norm_num)) (imul_nx (-23563667/10000000000) (23563667/10000000000) pt131.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-129698223/1250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-126480861/1250000000) := imul_px (-129698223/1250000000) (-126480861/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-1474506919/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1446493879/10000000000) := imul_px (-1474506919/10000000000) (-1446493879/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-20100243639/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-614655561/156250000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1425910557/1000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (15050412401/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (541919/131072) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (543009/131072) := imul_nn (541919/131072) (543009/131072) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2119/512) (545/131072) (by norm_num) hx32
  have hc32 : (-682812531/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1078521559/2000000000) := cos_encl2 _ (2119/512) (isub (-682812531/1250000000) (-1078521559/2000000000) (imul_py (-2713788741/5000000000) (-5427530561/10000000000) pt132.1 hd32.1 (by norm_num)) (imul_nx (-17461383/5000000000) (17461383/5000000000) pt132.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-210536523/250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-4188126181/5000000000) := sin_encl2 _ (2119/512) (iadd (-210536523/250000000) (-4188126181/5000000000) (imul_py (-524930809/625000000) (-4199410169/5000000000) pt132.2 hd32.1 (by norm_num)) (imul_nx (-2820997/1250000000) (2820997/1250000000) pt132.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-482821729/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-188093551/2000000000) := imul_px (-482821729/5000000000) (-188093551/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-297743827/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1460813683/10000000000) := imul_px (-297743827/2000000000) (-1460813683/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-2572883171/625000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40278423659/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (2554077287/2000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (6794799359/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4373785/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4382439/1048576) := imul_nn (4373785/1048576) (4382439/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8551/2048) (4327/1048576) (by norm_num) hx33
  have hc33 : (-2575942871/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-127023293/250000000) := cos_encl2 _ (8551/2048) (isub (-2575942871/5000000000) (-127023293/250000000) (imul_py (-5116430513/10000000000) (-5116386949/10000000000) pt133.1 hd33.1 (by norm_num)) (imul_nx (-35455229/10000000000) (35455229/10000000000) pt133.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4306547139/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8570794721/10000000000) := sin_encl2 _ (8551/2048) (iadd (-4306547139/5000000000) (-8570794721/10000000000) (imul_py (-8591981077/10000000000) (-4295953961/5000000000) pt133.2 hd33.1 (by norm_num)) (imul_nx (-21113201/10000000000) (21113201/10000000000) pt133.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-448414491/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-218119437/2500000000) := imul_px (-448414491/5000000000) (-218119437/2500000000) hp33 hc33 (by norm_num)
  have hi33 : (-74967429/500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-45991981/312500000) := imul_px (-74967429/500000000) (-45991981/312500000) hp33 hs33 (by norm_num)
  have hS33 : (-21031479859/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41150901407/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (2254207571/2000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (6058927663/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (275695/65536) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (276241/65536) := imul_nn (275695/65536) (276241/65536) hT hL34 (by norm_num)
  have hd34 := dtrig _ (539/128) (273/65536) (by norm_num) hx34
  have hc34 : (-2421758129/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-298151161/625000000) := cos_encl2 _ (539/128) (isub (-2421758129/5000000000) (-298151161/625000000) (imul_py (-4806988271/10000000000) (-4806946563/10000000000) pt134.1 hd34.1 (by norm_num)) (imul_nx (-36527987/10000000000) (36527987/10000000000) pt134.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4394440919/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8748757299/10000000000) := sin_encl2 _ (539/128) (iadd (-4394440919/5000000000) (-8748757299/10000000000) (imul_py (-876885761/1000000000) (-8768781527/10000000000) pt134.2 hd34.1 (by norm_num)) (imul_nx (-5006057/2500000000) (5006057/2500000000) pt134.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-830656819/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-403463541/5000000000) := imul_px (-830656819/10000000000) (-403463541/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-30145639/200000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1479872067/10000000000) := imul_px (-30145639/200000000) (-1479872067/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42893616537/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41957828489/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (1952751181/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (10637983259/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (2223725/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2228115/524288) := imul_nn (2223725/524288) (2228115/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8695/2048) (2195/524288) (by norm_num) hx35
  have hc35 : (-1134387437/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4462735383/10000000000) := cos_encl2 _ (8695/2048) (isub (-1134387437/2500000000) (-4462735383/10000000000) (imul_py (-2250081143/5000000000) (-900024569/2000000000) pt135.1 hd35.1 (by norm_num)) (imul_nx (-18693731/5000000000) (18693731/5000000000) pt135.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-139828817/156250000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8911284991/10000000000) := sin_encl2 _ (8695/2048) (iadd (-139828817/156250000) (-8911284991/10000000000) (imul_py (-2232550943/2500000000) (-8930125507/10000000000) pt135.2 hd35.1 (by norm_num)) (imul_nx (-4710129/2500000000) (4710129/2500000000) pt135.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-766986681/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-743935353/10000000000) := imul_px (-766986681/10000000000) (-743935353/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-37816653/250000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-297101189/2000000000) := imul_px (-37816653/250000000) (-297101189/2000000000) hp35 hs35 (by norm_num)
  have hS35 : (-21830301609/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-21350881921/5000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (1650217957/2000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (4576238657/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have e1 := imul_nx (4236815631/2000000000) (21830301609/10000000000) hM hS35 (by norm_num)
  have e2 := imul_nn (4921646133/5000000000) (547003527/500000000) hT hI35 (by norm_num)
  have e3 := icmul (-5368906767/2000000000) (-5207547471/2000000000) (((35:ℕ)):ℝ) (by positivity) hr35 (by norm_num)
  have hPR : (2091418293/5000000000) ≤ PRe 35 σ t ∧ PRe 35 σ t ≤ (3366317397/5000000000) := iadd (2091418293/5000000000) (3366317397/5000000000) (iadd (31027370421/10000000000) (32770372149/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-10437612957/2000000000) (-50941869833/10000000000) hT hS35 (by norm_num)
  have f2 := imul_py (-4576238657/10000000000) (-4093314073/10000000000) hM hI35 (by norm_num)
  have f3 := icmul (-264716571/50000000) (-2079708323/400000000) (((35:ℕ)):ℝ) (by positivity) hi35 (by norm_num)
  have hPI : (3897957363/10000000000) ≤ PIm 35 σ t ∧ PIm 35 σ t ≤ (411105189/625000000) := isub (3897957363/10000000000) (411105189/625000000) (isub (-6011843839/1250000000) (-5795703897/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2091418293/5000000000)^2 ≤ PRe 35 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3897957363/10000000000)^2 ≤ PIm 35 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 35 σ t (1/2) (129/256) (153/128) (1417935/8388608) (2091418293/5000000000) (3897957363/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp35.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨48, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp137 rp138 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt136.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt136.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt136.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt136.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4753951267/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4786235609/10000000000) := imul_nn (4753951267/10000000000) (4786235609/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1032998411/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5196854589/10000000000) := imul_nn (1032998411/2000000000) (5196854589/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14753951267/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14786235609/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1032998411/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5196854589/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp140 rp141 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt139.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt139.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt139.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt139.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (291669721/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1493944573/10000000000) := imul_nn (291669721/2000000000) (1493944573/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2763748783/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5559098463/10000000000) := imul_nn (2763748783/5000000000) (5559098463/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (506634371/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8140090091/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10692489621/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2688988263/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp143 rp144 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt142.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt142.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt142.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt142.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-85692513/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-394087027/10000000000) := imul_px (-85692513/2000000000) (-394087027/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (153992089/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2478607371/5000000000) := imul_nn (153992089/312500000) (2478607371/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15783837307/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3177218631/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15620236469/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7856583897/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp146 rp147 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt145.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt145.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt145.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt145.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1536341753/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-747334207/5000000000) := imul_px (-1536341753/10000000000) (-747334207/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (103599273/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4181873773/10000000000) := imul_nn (103599273/250000000) (4181873773/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7123747777/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14391424741/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19764207389/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19895041567/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt148.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt148.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt148.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt148.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2192065709/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-268373891/1250000000) := imul_px (-2192065709/10000000000) (-268373891/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (1693240999/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3429383243/10000000000) := imul_nn (1693240999/5000000000) (3429383243/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2411085969/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12244433613/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23150689387/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2332442481/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp152 rp153 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt151.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt151.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt151.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt151.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1285520967/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1263023199/5000000000) := imul_px (-1285520967/5000000000) (-1263023199/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2710629689/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2755302063/10000000000) := imul_nn (2710629689/10000000000) (2755302063/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (9484387911/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1943677443/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6465329769/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26079726873/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp155 rp156 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt154.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt154.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt154.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt154.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-694761223/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-683669049/2500000000) := imul_px (-694761223/2500000000) (-683669049/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (424355967/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (216742961/1000000000) := imul_nn (424355967/2000000000) (216742961/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (6705343019/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6983711019/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27983098911/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28247156483/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp158 rp159 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt157.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt157.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt157.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt157.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-287586287/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2834046537/10000000000) := imul_px (-287586287/1000000000) (-2834046537/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (807236841/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (829336487/5000000000) := imul_nn (807236841/5000000000) (829336487/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3829480149/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2074832241/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29597572593/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29905829457/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp161 rp162 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt160.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt160.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt160.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt160.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2899905367/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2860628187/10000000000) := imul_px (-2899905367/10000000000) (-2860628187/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (147232373/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (610332701/5000000000) := imul_nn (147232373/1250000000) (610332701/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (464787391/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (257807259/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30775431577/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31126494859/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp164 rp165 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt163.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt163.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt163.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt163.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1437446827/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-44350819/156250000) := imul_px (-1437446827/5000000000) (-44350819/156250000) hp11 hc11 (by norm_num)
  have hi11 : (401641771/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (844414987/10000000000) := imul_nn (401641771/5000000000) (844414987/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-243164859/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1549416121/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31578715119/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15985454923/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp167 rp168 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt166.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt166.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt166.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt166.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1408524313/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1391954949/5000000000) := imul_px (-1408524313/5000000000) (-1391954949/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (482769599/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (32538139/625000000) := imul_nn (482769599/10000000000) (32538139/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-2381183749/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-4333326019/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16030742359/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3249152007/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp170 rp171 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt169.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt169.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt169.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt169.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-684527401/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-541605547/2000000000) := imul_px (-684527401/2500000000) (-541605547/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (204690957/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (48101693/2000000000) := imul_nn (204690957/10000000000) (48101693/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3750238551/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3520676877/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1290647027/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6546405707/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp173 rp174 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt172.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt172.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt172.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt172.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1322628179/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-261784549/1000000000) := imul_px (-1322628179/5000000000) (-261784549/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-17398973/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-43717/312500000) := imul_px (-17398973/5000000000) (-43717/312500000) hp14 hs14 (by norm_num)
  have hS14 : (-507286673/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2414799811/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32231377729/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32730629591/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp176 rp177 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt175.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt175.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt175.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt175.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2546211383/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-503289241/2000000000) := imul_px (-2546211383/10000000000) (-503289241/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-121650153/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-208010049/10000000000) := imul_px (-121650153/5000000000) (-208010049/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-12691944843/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-12175645449/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31988077423/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16261309771/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp179 rp180 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt178.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt178.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt178.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt178.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-305215529/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2410108407/10000000000) := imul_px (-305215529/1250000000) (-2410108407/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-424570759/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-388602311/10000000000) := imul_px (-424570759/10000000000) (-388602311/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-605346763/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-56975601/39062500) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3945438333/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32134017231/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp182 rp183 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt181.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt181.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt181.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt181.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-145917131/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1150714183/5000000000) := imul_px (-145917131/625000000) (-1150714183/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-58178441/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-21780427/400000000) := imul_px (-58178441/1000000000) (-21780427/400000000) hp17 hs17 (by norm_num)
  have hS17 : (-17468343171/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-8443591111/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15490861127/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (7897376639/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp185 rp186 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt184.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt184.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt184.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt184.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2226692021/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2192046523/10000000000) := imul_px (-2226692021/10000000000) (-2192046523/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-179708853/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-136091263/2000000000) := imul_px (-179708853/2500000000) (-136091263/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-2461879399/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3815845749/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15131443421/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (30909050241/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp188 rp189 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230665/65536) := imul_nn (229751/65536) (230665/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3597/1024) (457/65536) (by norm_num) hx19
  have hc19 : (-4672284243/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9293765741/10000000000) := cos_encl2 _ (3597/1024) (isub (-4672284243/5000000000) (-9293765741/10000000000) (imul_py (-1863856081/2000000000) (-4659526911/5000000000) pt187.1 hd19.1 (by norm_num)) (imul_nx (-25288081/10000000000) (25288081/10000000000) pt187.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3691418337/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3561358511/10000000000) := sin_encl2 _ (3597/1024) (iadd (-3691418337/10000000000) (-3561358511/10000000000) (imul_py (-362643251/1000000000) (-1813172169/5000000000) pt187.2 hd19.1 (by norm_num)) (imul_nx (-64985827/10000000000) (64985827/10000000000) pt187.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-66227391/312500000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-520911993/2500000000) := imul_px (-66227391/312500000) (-520911993/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-418592693/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-159690219/2000000000) := imul_px (-418592693/5000000000) (-159690219/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2726788963/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-21162876717/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1839106341/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (15055299573/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp191 rp192 h1 h2
  have hx20 : (3739877/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3739877/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7319/2048) (7451/1048576) (by norm_num) hx20
  have hc20 : (-9110484939/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1131341927/1250000000) := cos_encl2 _ (7319/2048) (isub (-9110484939/10000000000) (-1131341927/1250000000) (imul_py (-4540362403/5000000000) (-9080495549/10000000000) pt190.1 hd20.1 (by norm_num)) (imul_nx (-29760133/10000000000) (29760133/10000000000) pt190.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-850531311/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1030874673/2500000000) := sin_encl2 _ (7319/2048) (iadd (-850531311/2000000000) (-1030874673/2500000000) (imul_py (-1047032623/2500000000) (-837604951/2000000000) pt190.2 hd20.1 (by norm_num)) (imul_nx (-64526063/10000000000) (64526063/10000000000) pt190.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2013467817/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1976989203/10000000000) := imul_px (-2013467817/10000000000) (-1976989203/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-46993037/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-450356353/5000000000) := imul_px (-46993037/500000000) (-450356353/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-23827779521/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-72312081/31250000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7121460179/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (730247161/250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (950145/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (953983/262144) := imul_nn (950145/262144) (953983/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3719/1024) (1919/262144) (by norm_num) hx21
  have hc21 : (-4428325399/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4393739777/5000000000) := cos_encl2 _ (3719/1024) (isub (-4428325399/5000000000) (-4393739777/5000000000) (imul_py (-1102772921/1250000000) (-1102743373/1250000000) pt193.1 hd21.1 (by norm_num)) (imul_nx (-3446743/1000000000) (3446743/1000000000) pt193.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-37288963/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4643697211/10000000000) := sin_encl2 _ (3719/1024) (iadd (-37288963/78125000) (-4643697211/10000000000) (imul_py (-4708405317/10000000000) (-2354139579/5000000000) pt193.2 hd21.1 (by norm_num)) (imul_nx (-64581947/10000000000) (64581947/10000000000) pt193.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-59682263/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1872511469/10000000000) := imul_px (-59682263/312500000) (-1872511469/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-12865481/125000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-989518807/10000000000) := imul_px (-12865481/125000000) (-989518807/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-25737611937/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-25012377389/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6864150559/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28220367633/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp197 rp198 h1 h2
  have hx22 : (3859009/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3859009/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (59/16) (7615/1048576) (by norm_num) hx22
  have hc22 : (-8584270587/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8508635121/10000000000) := cos_encl2 _ (59/16) (isub (-8584270587/10000000000) (-8508635121/10000000000) (imul_py (-8546565541/10000000000) (-8546340167/10000000000) pt196.1 hd22.1 (by norm_num)) (imul_nx (-18852523/5000000000) (18852523/5000000000) pt196.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5254004861/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-51297337/100000000) := sin_encl2 _ (59/16) (iadd (-5254004861/10000000000) (-51297337/100000000) (imul_py (-5191937737/10000000000) (-648975103/1250000000) pt196.2 hd22.1 (by norm_num)) (imul_nx (-15516781/2500000000) (15516781/2500000000) pt196.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1808208779/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1770763791/10000000000) := imul_px (-1808208779/10000000000) (-1770763791/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-221342923/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1067568013/10000000000) := imul_px (-221342923/2000000000) (-1067568013/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-6886455179/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-1339157059/500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (26349887621/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1357639981/500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp200 rp201 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3930323/1048576) := imul_nn (3914541/1048576) (3930323/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7661/2048) (7891/1048576) (by norm_num) hx23
  have hc23 : (-4150351601/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4107796877/5000000000) := cos_encl2 _ (7661/2048) (isub (-4150351601/5000000000) (-4107796877/5000000000) (imul_py (-41291327/50000000) (-2064507889/2500000000) pt199.1 hd23.1 (by norm_num)) (imul_nx (-21218901/5000000000) (21218901/5000000000) pt199.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1425347329/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5576935403/10000000000) := sin_encl2 _ (7661/2048) (iadd (-1425347329/2500000000) (-5576935403/10000000000) (imul_py (-5639242201/10000000000) (-2819541259/5000000000) pt199.2 hd23.1 (by norm_num)) (imul_nx (-12429423/2000000000) (12429423/2000000000) pt199.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-17097477/100000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-5223797/31250000) := imul_px (-17097477/100000000) (-5223797/31250000) hp23 hc23 (by norm_num)
  have hi23 : (-1174350779/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-567365511/5000000000) := imul_px (-1174350779/10000000000) (-567365511/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-914236513/312500000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-1422737811/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12587768421/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (13009034299/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp203 rp204 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3983685/1048576) := imul_nn (3967675/1048576) (3983685/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7765/2048) (8005/1048576) (by norm_num) hx24
  have hc24 : (-2001892641/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-24734211/31250000) := cos_encl2 _ (7765/2048) (isub (-2001892641/2500000000) (-24734211/31250000) (imul_py (-7961375041/10000000000) (-7961143043/10000000000) pt202.1 hd24.1 (by norm_num)) (imul_nx (-46195523/10000000000) (46195523/10000000000) pt202.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1222387193/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5990202763/10000000000) := sin_encl2 _ (7765/2048) (iadd (-1222387193/2000000000) (-5990202763/10000000000) (imul_py (-6051157531/10000000000) (-6050981197/10000000000) pt202.2 hd24.1 (by norm_num)) (imul_nx (-30389217/5000000000) (30389217/5000000000) pt202.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1614373599/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-788005511/5000000000) := imul_px (-1614373599/10000000000) (-788005511/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1232202449/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1192759087/10000000000) := imul_px (-1232202449/10000000000) (-1192759087/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-6173988403/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-15015383621/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23943334393/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24825309511/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp206 rp207 h1 h2
  have hx25 : (2009137/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (2017231/524288) := imul_nn (2009137/524288) (2017231/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (983/256) (4047/524288) (by norm_num) hx25
  have hc25 : (-7709301009/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1902456157/2500000000) := cos_encl2 _ (983/256) (isub (-7709301009/10000000000) (-1902456157/2500000000) (imul_py (-7659676917/10000000000) (-95743109/125000000) pt205.1 hd25.1 (by norm_num)) (imul_nx (-12406023/2500000000) (12406023/2500000000) pt205.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6487916027/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1592368449/2500000000) := sin_encl2 _ (983/256) (iadd (-6487916027/10000000000) (-1592368449/2500000000) (imul_py (-257151627/400000000) (-1607149787/2500000000) pt205.2 hd25.1 (by norm_num)) (imul_nx (-7390669/1250000000) (7390669/1250000000) pt205.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1522595607/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-296833497/2000000000) := imul_px (-1522595607/10000000000) (-296833497/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1281370701/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-24845161/200000000) := imul_px (-1281370701/10000000000) (-24845161/200000000) hp25 hs25 (by norm_num)
  have hS25 : (-16196268811/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-31514934727/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (5665490923/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (23583051461/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp209 rp210 h1 h2
  have hx26 : (4067419/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4083621/1048576) := imul_nn (4067419/1048576) (4083621/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (995/256) (8101/1048576) (by norm_num) hx26
  have hc26 : (-7402409403/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3648709691/5000000000) := cos_encl2 _ (995/256) (isub (-7402409403/10000000000) (-3648709691/5000000000) (imul_py (-1837506017/2500000000) (-7349804717/10000000000) pt208.1 hd26.1 (by norm_num)) (imul_nx (-10477067/2000000000) (10477067/2000000000) pt208.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6837429167/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-420228651/625000000) := sin_encl2 _ (995/256) (iadd (-6837429167/10000000000) (-420228651/625000000) (imul_py (-6780644971/10000000000) (-1695110653/2500000000) pt208.2 hd26.1 (by norm_num)) (imul_nx (-14196049/2500000000) (14196049/2500000000) pt208.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1433373831/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-139517233/1000000000) := imul_px (-1433373831/10000000000) (-139517233/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1323973251/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-321369161/2500000000) := imul_px (-1323973251/10000000000) (-321369161/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-33825911453/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-32910107057/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21337990441/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (22297574817/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp212 rp213 h1 h2
  have hx27 : (4114325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4130923/1048576) := imul_nn (4114325/1048576) (4130923/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2013/512) (8299/1048576) (by norm_num) hx27
  have hc27 : (-7094336271/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3490834029/5000000000) := cos_encl2 _ (2013/512) (isub (-7094336271/10000000000) (-3490834029/5000000000) (imul_py (-3519056191/5000000000) (-7037891947/10000000000) pt211.1 hd27.1 (by norm_num)) (imul_nx (-56223889/10000000000) (56223889/10000000000) pt211.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3579786903/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7047944421/10000000000) := sin_encl2 _ (2013/512) (iadd (-3579786903/5000000000) (-7047944421/10000000000) (imul_py (-7103870361/10000000000) (-3551823933/5000000000) pt211.2 hd27.1 (by norm_num)) (imul_nx (-11140689/2000000000) (11140689/2000000000) pt211.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1347841841/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-81841677/625000000) := imul_px (-1347841841/10000000000) (-81841677/625000000) hp27 hc27 (by norm_num)
  have hi27 : (-680118109/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-660948743/5000000000) := imul_px (-680118109/5000000000) (-660948743/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17586876647/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-34219573889/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (19977754223/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (20975677331/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp215 rp216 h1 h2
  have hx28 : (2079939/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2088253/524288) := imul_nn (2079939/524288) (2088253/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8141/2048) (4157/524288) (by norm_num) hx28
  have hc28 : (-3390774169/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6663943711/10000000000) := cos_encl2 _ (8141/2048) (isub (-3390774169/5000000000) (-6663943711/10000000000) (imul_py (-3361425843/5000000000) (-6722640363/10000000000) pt214.1 hd28.1 (by norm_num)) (imul_nx (-14674163/2500000000) (14674163/2500000000) pt214.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-372811361/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3674692789/5000000000) := sin_encl2 _ (8141/2048) (iadd (-372811361/500000000) (-3674692789/5000000000) (imul_py (-7402922749/10000000000) (-7402690049/10000000000) pt214.2 hd28.1 (by norm_num)) (imul_nx (-53304471/10000000000) (53304471/10000000000) pt214.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1265019569/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1227004237/10000000000) := imul_px (-1265019569/10000000000) (-1227004237/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-173859141/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1353211797/10000000000) := imul_px (-173859141/1250000000) (-1353211797/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-36438772863/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17723289063/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3717376219/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (9811232767/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp218 rp219 h1 h2
  have hx29 : (131373/32768) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (131891/32768) := imul_nn (131373/32768) (131891/32768) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8227/2048) (259/32768) (by norm_num) hx29
  have hc29 : (-1293368773/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3172629651/5000000000) := cos_encl2 _ (8227/2048) (isub (-1293368773/2000000000) (-3172629651/5000000000) (imul_py (-6406151639/10000000000) (-800743941/1250000000) pt217.1 hd29.1 (by norm_num)) (imul_nx (-30346113/5000000000) (30346113/5000000000) pt217.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-966156951/1250000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7627746627/10000000000) := sin_encl2 _ (8227/2048) (iadd (-966156951/1250000000) (-7627746627/10000000000) (imul_py (-7678621047/10000000000) (-1919595297/2500000000) pt217.2 hd29.1 (by norm_num)) (imul_nx (-50634561/10000000000) (50634561/10000000000) pt217.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-592585889/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1147691233/10000000000) := imul_px (-592585889/5000000000) (-1147691233/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1416532671/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1379659603/10000000000) := imul_px (-1416532671/10000000000) (-1379659603/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-37623944641/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36594269359/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2146293553/1250000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (18242805931/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp221 rp222 h1 h2
  have hx30 : (4246261/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4263179/1048576) := imul_nn (4246261/1048576) (4263179/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4155/1024) (8459/1048576) (by norm_num) hx30
  have hc30 : (-769221239/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1205119379/2000000000) := cos_encl2 _ (4155/1024) (isub (-769221239/1250000000) (-1205119379/2000000000) (imul_py (-6089782483/10000000000) (-1522396081/2500000000) pt220.1 hd30.1 (by norm_num)) (imul_nx (-63987429/10000000000) (63987429/10000000000) pt220.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3990498147/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7882484047/10000000000) := sin_encl2 _ (4155/1024) (iadd (-3990498147/5000000000) (-7882484047/10000000000) (imul_py (-396593461/500000000) (-7931611121/10000000000) pt220.2 hd30.1 (by norm_num)) (imul_nx (-24563537/5000000000) (24563537/5000000000) pt220.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-554346039/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-267817579/2500000000) := imul_px (-554346039/5000000000) (-267817579/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-718946881/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-350349987/2500000000) := imul_px (-718946881/5000000000) (-350349987/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-38732636719/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1506621587/400000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (7866227331/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (16841405983/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp224 rp225 h1 h2
  have hx31 : (2143599/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2152081/524288) := imul_nn (2143599/524288) (2152081/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4195/1024) (4241/524288) (by norm_num) hx31
  have hc31 : (-5841413307/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1141830383/2000000000) := cos_encl2 _ (4195/1024) (isub (-5841413307/10000000000) (-1141830383/2000000000) (imul_py (-5775377087/10000000000) (-1155037627/2000000000) pt223.1 hd31.1 (by norm_num)) (imul_nx (-3301811/500000000) (3301811/500000000) pt223.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-4105178747/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8116655599/10000000000) := sin_encl2 _ (4195/1024) (iadd (-4105178747/5000000000) (-8116655599/10000000000) (imul_py (-816364009/1000000000) (-8163373003/10000000000) pt223.2 hd31.1 (by norm_num)) (imul_nx (-11679351/2500000000) (11679351/2500000000) pt223.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-258792569/2500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-499124781/5000000000) := imul_px (-258792569/2500000000) (-499124781/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1454976319/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-283840683/2000000000) := imul_px (-1454976319/10000000000) (-283840683/2000000000) hp31 hs31 (by norm_num)
  have hS31 : (-7953561399/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38663789237/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (14277478343/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1927775321/1250000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp227 rp228 h1 h2
  have hx32 : (4326337/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4343871/1048576) := imul_nn (4326337/1048576) (4343871/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8467/2048) (8767/1048576) (by norm_num) hx32
  have hc32 : (-5534456047/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1078844253/2000000000) := cos_encl2 _ (8467/2048) (isub (-5534456047/10000000000) (-1078844253/2000000000) (imul_py (-5464434153/10000000000) (-5464243159/10000000000) pt226.1 hd32.1 (by norm_num)) (imul_nx (-35010947/5000000000) (35010947/5000000000) pt226.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8420647647/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2082245039/2500000000) := sin_encl2 _ (8467/2048) (iadd (-8420647647/10000000000) (-2082245039/2500000000) (imul_py (-8374960263/10000000000) (-418733377/500000000) pt226.2 hd32.1 (by norm_num)) (imul_nx (-5710923/1250000000) (5710923/1250000000) pt226.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-48260383/500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-185619847/2000000000) := imul_px (-48260383/500000000) (-185619847/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-734279353/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-143303727/1000000000) := imul_px (-734279353/5000000000) (-143303727/1000000000) hp32 hs32 (by norm_num)
  have hS32 : (-8146602931/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-4948986059/1250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (12808919637/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (6994582649/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp230 rp231 h1 h2
  have hx33 : (1091313/262144) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (1095695/262144) := imul_nn (1091313/262144) (1095695/262144) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8543/2048) (2191/262144) (by norm_num) hx33
  have hc33 : (-261079901/500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-634766217/1250000000) := cos_encl2 _ (8543/2048) (isub (-261079901/500000000) (-634766217/1250000000) (imul_py (-2574976909/5000000000) (-2574886969/5000000000) pt229.1 hd33.1 (by norm_num)) (imul_nx (-35822101/5000000000) (35822101/5000000000) pt229.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4307486421/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8528586793/10000000000) := sin_encl2 _ (8543/2048) (iadd (-4307486421/5000000000) (-8528586793/10000000000) (imul_py (-8571929519/10000000000) (-2142907529/2500000000) pt229.2 hd33.1 (by norm_num)) (imul_nx (-43043323/10000000000) (43043323/10000000000) pt229.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-896633973/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-860167561/10000000000) := imul_px (-896633973/10000000000) (-860167561/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-739666027/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1444629043/10000000000) := imul_px (-739666027/5000000000) (-1444629043/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-10407412157/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-40452056033/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (11329587583/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (2508907251/2000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp233 rp234 h1 h2
  have hx34 : (2201261/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2210131/524288) := imul_nn (2201261/524288) (2210131/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (1077/256) (4435/524288) (by norm_num) hx34
  have hc34 : (-4915222021/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2383507243/5000000000) := cos_encl2 _ (1077/256) (isub (-4915222021/10000000000) (-2383507243/5000000000) (imul_py (-4841204859/10000000000) (-151282239/312500000) pt232.1 hd34.1 (by norm_num)) (imul_nx (-37008581/5000000000) (37008581/5000000000) pt232.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8790965653/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1741749641/2000000000) := sin_encl2 _ (1077/256) (iadd (-8790965653/10000000000) (-1741749641/2000000000) (imul_py (-8750013459/10000000000) (-8749700399/10000000000) pt232.2 hd34.1 (by norm_num)) (imul_nx (-20476097/5000000000) (20476097/5000000000) pt232.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-415711189/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-24853749/312500000) := imul_px (-415711189/5000000000) (-24853749/312500000) hp34 hc34 (by norm_num)
  have hi34 : (-1487014327/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-290590321/2000000000) := imul_px (-1487014327/10000000000) (-290590321/2000000000) hp34 hs34 (by norm_num)
  have hS34 : (-21230535503/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41247376001/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (1230321657/1250000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (221831693/200000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp236 rp237 h1 h2
  have hx35 : (1109569/262144) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (1114047/262144) := imul_nn (1109569/262144) (1114047/262144) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4343/1024) (2239/262144) (by norm_num) hx35
  have hc35 : (-1153866737/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-278943313/625000000) := cos_encl2 _ (4343/1024) (isub (-1153866737/2500000000) (-278943313/625000000) (imul_py (-2269681383/5000000000) (-453919719/1000000000) pt235.1 hd35.1 (by norm_num)) (imul_nx (-38052091/5000000000) (38052091/5000000000) pt235.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8949112687/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8871245311/10000000000) := sin_encl2 _ (4343/1024) (iadd (-8949112687/10000000000) (-8871245311/10000000000) (imul_py (-8910341503/10000000000) (-1782003299/2000000000) pt235.2 hd35.1 (by norm_num)) (imul_nx (-2423199/625000000) (2423199/625000000) pt235.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-769396991/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-366866869/5000000000) := imul_px (-769396991/10000000000) (-366866869/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-372953617/2500000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-182304401/1250000000) := imul_px (-372953617/2500000000) (-182304401/1250000000) hp35 hs35 (by norm_num)
  have hS35 : (-43230467997/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-41981109739/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (2087689697/2500000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (4816574721/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp239 rp240 h1 h2
  have hx36 : (4473623/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4491497/1048576) := imul_nn (4473623/1048576) (4491497/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8755/2048) (8937/1048576) (by norm_num) hx36
  have hc36 : (-2156922197/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4159284777/10000000000) := cos_encl2 _ (8755/2048) (isub (-2156922197/5000000000) (-4159284777/10000000000) (imul_py (-169465661/400000000) (-2118243823/5000000000) pt238.1 hd36.1 (by norm_num)) (imul_nx (-77202869/10000000000) (77202869/10000000000) pt238.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4547151147/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-9021755607/10000000000) := sin_encl2 _ (8755/2048) (iadd (-4547151147/5000000000) (-9021755607/10000000000) (imul_py (-9058193451/10000000000) (-181157289/200000000) pt238.2 hd36.1 (by norm_num)) (imul_nx (-36108843/10000000000) (36108843/10000000000) pt238.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-177245117/2500000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-84259419/1250000000) := imul_px (-177245117/2500000000) (-84259419/1250000000) hp36 hc36 (by norm_num)
  have hi36 : (-1494648881/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-731056349/5000000000) := imul_px (-1494648881/10000000000) (-731056349/5000000000) hp36 hs36 (by norm_num)
  have hS36 : (-8787889693/2000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42655185091/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (6856109907/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1021379593/1250000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp242 rp243 h1 h2
  have hx37 : (2253945/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2262919/524288) := imul_nn (2253945/524288) (2262919/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4411/1024) (4487/524288) (by norm_num) hx37
  have hc37 : (-2008378517/5000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1929639417/5000000000) := cos_encl2 _ (4411/1024) (isub (-2008378517/5000000000) (-1929639417/5000000000) (imul_py (-787618009/2000000000) (-3937945823/10000000000) pt241.1 hd37.1 (by norm_num)) (imul_nx (-78666989/10000000000) (78666989/10000000000) pt241.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9225626163/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9157883033/10000000000) := sin_encl2 _ (4411/1024) (iadd (-9225626163/10000000000) (-9157883033/10000000000) (imul_py (-287247591/312500000) (-2297896571/2500000000) pt241.2 hd37.1 (by norm_num)) (imul_nx (-33703251/10000000000) (33703251/10000000000) pt241.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-325551249/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-308406397/5000000000) := imul_px (-325551249/5000000000) (-308406397/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-299088453/2000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-146366709/1000000000) := imul_px (-299088453/2000000000) (-146366709/1000000000) hp37 hs37 (by norm_num)
  have hS37 : (-44590550963/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-8654399577/2000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (2680333821/5000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (3353684827/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp245 rp246 h1 h2
  have hx38 : (141907/32768) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (142477/32768) := imul_nn (141907/32768) (142477/32768) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8887/2048) (285/32768) (by norm_num) hx38
  have hc38 : (-1862706689/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-356328857/1000000000) := cos_encl2 _ (8887/2048) (isub (-1862706689/5000000000) (-356328857/1000000000) (imul_py (-3644419897/10000000000) (-3644282051/10000000000) pt244.1 hd38.1 (by norm_num)) (imul_nx (-80993481/10000000000) (80993481/10000000000) pt244.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2335989577/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-928021133/1000000000) := sin_encl2 _ (8887/2048) (iadd (-2335989577/2500000000) (-928021133/1000000000) (imul_py (-931226093/1000000000) (-2327977177/2500000000) pt244.2 hd38.1 (by norm_num)) (imul_nx (-15848689/5000000000) (15848689/5000000000) pt244.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-148953941/2500000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-112369047/2000000000) := imul_px (-148953941/2500000000) (-112369047/2000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1494405343/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1463266983/10000000000) := imul_px (-1494405343/10000000000) (-1463266983/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-45186366727/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-547923039/125000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (3866262299/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (5244102671/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp248 rp249 h1 h2
  have hx39 : (4573813/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4592011/1048576) := imul_nn (4573813/1048576) (4592011/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8951/2048) (9099/1048576) (by norm_num) hx39
  have hc39 : (-3433435379/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3269797927/10000000000) := cos_encl2 _ (8951/2048) (isub (-3433435379/10000000000) (-3269797927/10000000000) (imul_py (-837919937/2500000000) (-1675776779/5000000000) pt247.1 hd39.1 (by norm_num)) (imul_nx (-81755631/10000000000) (81755631/10000000000) pt247.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9450668027/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9392145023/10000000000) := sin_encl2 _ (8951/2048) (iadd (-9450668027/10000000000) (-9392145023/10000000000) (imul_py (-2355395971/2500000000) (-4710614583/5000000000) pt247.2 hd39.1 (by norm_num)) (imul_nx (-29084143/10000000000) (29084143/10000000000) pt247.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-108395661/2000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-31800797/625000000) := imul_px (-108395661/2000000000) (-31800797/625000000) hp39 hc39 (by norm_num)
  have hi39 : (-1491816933/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1461510241/10000000000) := imul_px (-1491816933/10000000000) (-1461510241/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-5716043129/1250000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-346426999/78125000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1187222683/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (378259243/1000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp251 rp252 h1 h2
  have hx40 : (4605421/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4623891/1048576) := imul_nn (4605421/1048576) (4623891/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (9013/2048) (9235/1048576) (by norm_num) hx40
  have hc40 : (-3148796911/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1490505933/5000000000) := cos_encl2 _ (9013/2048) (isub (-3148796911/10000000000) (-1490505933/5000000000) (imul_py (-191560239/625000000) (-3064844953/10000000000) pt250.1 hd40.1 (by norm_num)) (imul_nx (-83833087/10000000000) (83833087/10000000000) pt250.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9545711927/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9491355367/10000000000) := sin_encl2 _ (9013/2048) (iadd (-9545711927/10000000000) (-9491355367/10000000000) (imul_py (-9518718231/10000000000) (-9518349063/10000000000) pt250.2 hd40.1 (by norm_num)) (imul_nx (-843553/312500000) (843553/312500000) pt250.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-490746359/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-457949097/10000000000) := imul_px (-490746359/10000000000) (-457949097/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-297543697/2000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-145808129/1000000000) := imul_px (-297543697/2000000000) (-145808129/1000000000) hp40 hs40 (by norm_num)
  have hS40 : (-46219091391/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-44800604969/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (886726881/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (116225557/500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp254 rp255 h1 h2
  have hx41 : (4636249/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4654503/1048576) := imul_nn (4636249/1048576) (4654503/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9073/2048) (9127/1048576) (by norm_num) hx41
  have hc41 : (-2868418377/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2701115671/10000000000) := cos_encl2 _ (9073/2048) (isub (-2868418377/10000000000) (-2701115671/10000000000) (imul_py (-2784819771/10000000000) (-2784714277/10000000000) pt253.1 hd41.1 (by norm_num)) (imul_nx (-41799303/5000000000) (41799303/5000000000) pt253.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-4814327069/5000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2394952783/2500000000) := sin_encl2 _ (9073/2048) (iadd (-4814327069/5000000000) (-2394952783/2500000000) (imul_py (-192088291/200000000) (-60025317/62500000) pt253.2 hd41.1 (by norm_num)) (imul_nx (-6059897/2500000000) (6059897/2500000000) pt253.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-22076031/500000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-40978023/1000000000) := imul_px (-22076031/500000000) (-40978023/1000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1482088309/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-181666471/1250000000) := imul_px (-1482088309/10000000000) (-181666471/1250000000) hp41 hs41 (by norm_num)
  have hS41 : (-46660612011/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-45210385199/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (-148840357/2500000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (217794843/2500000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp257 rp258 h1 h2
  have hx42 : (2333167/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2342417/524288) := imul_nn (2333167/524288) (2342417/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (2283/512) (4625/524288) (by norm_num) hx42
  have hc42 : (-2592410523/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2421517599/10000000000) := cos_encl2 _ (2283/512) (isub (-2592410523/10000000000) (-2421517599/10000000000) (imul_py (-501402567/2000000000) (-2506915287/10000000000) pt256.1 hd42.1 (by norm_num)) (imul_nx (-10674711/1250000000) (10674711/1250000000) pt256.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9702760533/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4829076349/5000000000) := sin_encl2 _ (2283/512) (iadd (-9702760533/10000000000) (-4829076349/5000000000) (imul_py (-193612899/200000000) (-9680268281/10000000000) pt256.2 hd42.1 (by norm_num)) (imul_nx (-22115583/10000000000) (22115583/10000000000) pt256.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-197110053/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-90723723/2500000000) := imul_px (-197110053/5000000000) (-90723723/2500000000) hp42 hc42 (by norm_num)
  have hi42 : (-1475469741/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1447395753/10000000000) := imul_px (-1475469741/10000000000) (-1447395753/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-47054832117/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-45573280091/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-2070831169/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (-576216381/10000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp260 rp261 h1 h2
  have hx43 : (2347669/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2357099/524288) := imul_nn (2347669/524288) (2357099/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9189/2048) (4715/524288) (by norm_num) hx43
  have hc43 : (-2324297857/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-429780209/2000000000) := cos_encl2 _ (9189/2048) (isub (-2324297857/10000000000) (-429780209/2000000000) (imul_py (-89465787/400000000) (-2236554227/10000000000) pt259.1 hd43.1 (by norm_num)) (imul_nx (-43826591/5000000000) (43826591/5000000000) pt259.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9766776503/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2431538351/2500000000) := sin_encl2 _ (9189/2048) (iadd (-9766776503/10000000000) (-2431538351/2500000000) (imul_py (-1218332753/1250000000) (-9746267883/10000000000) pt259.2 hd43.1 (by norm_num)) (imul_nx (-20114479/10000000000) (20114479/10000000000) pt259.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-349282873/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-63642951/2000000000) := imul_px (-349282873/10000000000) (-63642951/2000000000) hp43 hc43 (by norm_num)
  have hi43 : (-733849093/5000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1440273639/10000000000) := imul_px (-733849093/5000000000) (-1440273639/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-4740411499/1000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-22945747423/5000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-707705871/2000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (-100824501/500000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp263 rp264 h1 h2
  have hx44 : (1181103/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1185873/262144) := imul_nn (1181103/262144) (1185873/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (4623/1024) (2385/262144) (by norm_num) hx44
  have hc44 : (-2053751661/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-937627587/5000000000) := cos_encl2 _ (4623/1024) (isub (-2053751661/10000000000) (-937627587/5000000000) (imul_py (-245568009/1250000000) (-1964462763/10000000000) pt262.1 hd44.1 (by norm_num)) (imul_nx (-89207589/10000000000) (89207589/10000000000) pt262.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-4911501567/5000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9786850271/10000000000) := sin_encl2 _ (4623/1024) (iadd (-4911501567/5000000000) (-9786850271/10000000000) (imul_py (-9805129607/10000000000) (-4902361899/5000000000) pt262.2 hd44.1 (by norm_num)) (imul_nx (-17873527/10000000000) (17873527/10000000000) pt262.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-305071903/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-274469463/10000000000) := imul_px (-305071903/10000000000) (-274469463/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1459145383/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-44763767/312500000) := imul_px (-1459145383/10000000000) (-44763767/312500000) hp44 hs44 (by norm_num)
  have hS44 : (-47709186893/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-46165964309/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-2498837369/5000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-862232641/2500000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (308011/2097152) := rpow_mid 45 (by norm_num) rp266 rp267 h1 h2
  have hx45 : (1188005/262144) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (1192795/262144) := imul_nn (1188005/262144) (1192795/262144) hT hL45 (by norm_num)
  have hd45 := dtrig _ (2325/512) (2395/262144) (by norm_num) hx45
  have hc45 : (-448845289/2500000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-323052523/2000000000) := cos_encl2 _ (2325/512) (isub (-448845289/2500000000) (-323052523/2000000000) (imul_py (-1705357473/10000000000) (-852643149/5000000000) pt265.1 hd45.1 (by norm_num)) (imul_nx (-90023683/10000000000) (90023683/10000000000) pt265.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-2467273847/2500000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-393500927/400000000) := sin_encl2 _ (2325/512) (iadd (-2467273847/2500000000) (-393500927/400000000) (imul_py (-9853514901/10000000000) (-4926551831/5000000000) pt265.2 hd45.1 (by norm_num)) (imul_nx (-15580487/10000000000) (15580487/10000000000) pt265.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-65922397/2500000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-46746679/2000000000) := imul_px (-65922397/2500000000) (-46746679/2000000000) hp45 hc45 (by norm_num)
  have hi45 : (-1449484797/10000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-177939927/1250000000) := imul_px (-1449484797/10000000000) (-177939927/1250000000) hp45 hs45 (by norm_num)
  have hS45 : (-47972876481/10000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-5799962213/1250000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-1289431907/2000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-243622499/500000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (609237/4194304) := rpow_mid 46 (by norm_num) rp269 rp270 h1 h2
  have hx46 : (597471/131072) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (599841/131072) := imul_nn (597471/131072) (599841/131072) hT hL46 (by norm_num)
  have hd46 := dtrig _ (4677/1024) (1185/131072) (by norm_num) hx46
  have hc46 : (-1534444821/10000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1355466781/10000000000) := cos_encl2 _ (4677/1024) (isub (-1534444821/10000000000) (-1355466781/10000000000) (imul_py (-1444985329/10000000000) (-1444926273/10000000000) pt268.1 hd46.1 (by norm_num)) (imul_nx (-22364873/2500000000) (22364873/2500000000) pt268.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-4954057009/5000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-247039547/250000000) := sin_encl2 _ (4677/1024) (iadd (-4954057009/5000000000) (-247039547/250000000) (imul_py (-9895050147/10000000000) (-9894645751/10000000000) pt268.2 hd46.1 (by norm_num)) (imul_nx (-13063871/10000000000) (13063871/10000000000) pt268.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-111441679/5000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-96981563/5000000000) := imul_px (-111441679/5000000000) (-96981563/5000000000) hp46 hc46 (by norm_num)
  have hi46 : (-719593723/5000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1414023969/10000000000) := imul_px (-719593723/5000000000) (-1414023969/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-48195759839/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-4659366083/1000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-7886346981/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-6286473949/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (593673/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2410681/16777216) := rpow_mid 47 (by norm_num) rp272 rp273 h1 h2
  have hx47 : (2403379/524288) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (2413005/524288) := imul_nn (2403379/524288) (2413005/524288) hT hL47 (by norm_num)
  have hd47 := dtrig _ (9407/2048) (4813/524288) (by norm_num) hx47
  have hc47 : (-1279607071/10000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-274314211/2500000000) := cos_encl2 _ (9407/2048) (isub (-1279607071/10000000000) (-274314211/2500000000) (imul_py (-1188456997/10000000000) (-594203459/5000000000) pt271.1 hd47.1 (by norm_num)) (imul_nx (-45575037/5000000000) (45575037/5000000000) pt271.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-994003747/1000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-9917798851/10000000000) := sin_encl2 _ (9407/2048) (iadd (-994003747/1000000000) (-9917798851/10000000000) (imul_py (-1241140919/1250000000) (-9928708969/10000000000) pt271.2 hd47.1 (by norm_num)) (imul_nx (-5455059/5000000000) (5455059/5000000000) pt271.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-91931953/5000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-77654333/5000000000) := imul_px (-91931953/5000000000) (-77654333/5000000000) hp47 hc47 (by norm_num)
  have hi47 : (-357065491/2500000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-17547397/125000000) := imul_px (-357065491/2500000000) (-17547397/125000000) hp47 hs47 (by norm_num)
  have hS47 : (-9675924749/2000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-5843621187/1250000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-1862921789/2000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-7690265709/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2349439/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (1192621/8388608) := rpow_mid 48 (by norm_num) rp275 rp276 h1 h2
  have hx48 : (4832921/1048576) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (4852071/1048576) := imul_nn (4832921/1048576) (4852071/1048576) hT hL48 (by norm_num)
  have hd48 := dtrig _ (4729/1024) (9575/1048576) (by norm_num) hx48
  have hc48 : (-257941197/2500000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-849907047/10000000000) := cos_encl2 _ (4729/1024) (isub (-257941197/2500000000) (-849907047/10000000000) (imul_py (-940855531/10000000000) (-58801019/625000000) pt274.1 hd48.1 (by norm_num)) (imul_nx (-90909257/10000000000) (90909257/10000000000) pt274.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-9964232517/10000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-4973317367/5000000000) := sin_encl2 _ (4729/1024) (iadd (-9964232517/10000000000) (-4973317367/5000000000) (imul_py (-9955641159/10000000000) (-2488806523/2500000000) pt274.2 hd48.1 (by norm_num)) (imul_nx (-4295679/5000000000) (4295679/5000000000) pt274.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-2933751/200000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-59509419/5000000000) := imul_px (-2933751/200000000) (-59509419/5000000000) hp48 hc48 (by norm_num)
  have hi48 : (-283325981/2000000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-2720511/19531250) := imul_px (-283325981/2000000000) (-2720511/19531250) hp48 hs48 (by norm_num)
  have hS48 : (-9705262259/2000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-23433994167/5000000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-214624777/200000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-9083167341/10000000000) := SI_step 47 hI47 hi48 (by norm_num)
  have e1 := imul_nx (2883479751/1250000000) (4814719949/2000000000) hM hS48 (by norm_num)
  have e2 := imul_px (-6413591969/5000000000) (-2162929223/2000000000) hT hI48 (by norm_num)
  have e3 := icmul (-8801253/12500000) (-178528257/312500000) (((48:ℕ)):ℝ) (by positivity) hr48 (by norm_num)
  have hPR : (319965167/1000000000) ≤ PRe 48 σ t ∧ PRe 48 σ t ≤ (3773024703/5000000000) := iadd (319965167/1000000000) (3773024703/5000000000) (iadd (1024065407/1000000000) (1325895363/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5800410647/1000000000) (-5580219861/1000000000) hT hS48 (by norm_num)
  have f2 := imul_nx (178824857/400000000) (1330925131/2500000000) hM hI48 (by norm_num)
  have f3 := icmul (-849977943/125000000) (-65292264/9765625) (((48:ℕ)):ℝ) (by positivity) hi48 (by norm_num)
  have hPI : (1765735671/5000000000) ≤ PIm 48 σ t ∧ PIm 48 σ t ≤ (1545083081/2000000000) := isub (1765735671/5000000000) (1545083081/2000000000) (isub (-31663903497/5000000000) (-12054564007/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (319965167/1000000000)^2 ≤ PRe 48 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1765735671/5000000000)^2 ≤ PIm 48 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 48 σ t (129/256) (65/128) (153/128) (1192621/8388608) (319965167/1000000000) (1765735671/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp48.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (153/128) ≤ t) (h4 : t ≤ (1533/1280)) : ZC σ t := by
  refine ⟨35, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (1533/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (434137/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (435239/524288) := imul_nn (434137/524288) (435239/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (849/1024) (551/524288) (by norm_num) hx2
  have hc2 : (6747632089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6763133637/10000000000) := cos_encl2 _ (849/1024) (isub (6747632089/10000000000) (6763133637/10000000000) (imul_nn (6755380997/10000000000) (6755384729/10000000000) pt277.1 hd2.1 (by norm_num)) (imul_px (-1937227/2500000000) (1937227/2500000000) pt277.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3683071879/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7380346963/10000000000) := sin_encl2 _ (849/1024) (iadd (3683071879/5000000000) (7380346963/10000000000) (imul_nn (1843310831/2500000000) (7373247397/10000000000) pt277.2 hd2.1 (by norm_num)) (imul_px (-3549783/5000000000) (3549783/5000000000) pt277.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4758394063/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (956451757/2000000000) := imul_nn (4758394063/10000000000) (956451757/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (81165081/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (652336827/1250000000) := imul_nn (81165081/156250000) (652336827/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14758394063/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2956451757/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (81165081/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (652336827/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1376933/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1379675/1048576) := imul_nn (1376933/1048576) (1379675/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (673/512) (1371/1048576) (by norm_num) hx3
  have hc3 : (2522799673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1274048557/5000000000) := cos_encl2 _ (673/512) (isub (2522799673/10000000000) (1274048557/5000000000) (imul_nn (2535447309/10000000000) (1267724739/5000000000) pt278.1 hd3.1 (by norm_num)) (imul_px (-3161909/2500000000) (3161909/2500000000) pt278.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (386796509/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9676551133/10000000000) := sin_encl2 _ (673/512) (iadd (386796509/400000000) (9676551133/10000000000) (imul_nn (4836613897/5000000000) (302288627/312500000) pt278.2 hd3.1 (by norm_num)) (imul_px (-3315069/10000000000) (3315069/10000000000) pt278.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1450301371/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (183893123/1250000000) := imul_nn (1450301371/10000000000) (183893123/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (5559017563/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (698345129/1250000000) := imul_nn (5559017563/10000000000) (698345129/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8104347717/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16253403769/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10753582747/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (337670489/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (434387/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (435245/262144) := imul_nn (434387/262144) (435245/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3397/2048) (429/262144) (by norm_num) hx4
  have hc4 : (-894121381/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-26922389/312500000) := cos_encl2 _ (3397/2048) (isub (-894121381/10000000000) (-26922389/312500000) (imul_py (-877819503/10000000000) (-438909163/5000000000) pt279.1 hd4.1 (by norm_num)) (imul_px (-8150939/5000000000) (8150939/5000000000) pt279.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9959947239/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4981416847/5000000000) := sin_encl2 _ (3397/2048) (iadd (9959947239/10000000000) (4981416847/5000000000) (imul_nn (2490345949/2500000000) (9961397137/10000000000) pt279.2 hd4.1 (by norm_num)) (imul_nx (-1436557/10000000000) (1436557/10000000000) pt279.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-223530399/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-428431743/10000000000) := imul_px (-223530399/5000000000) (-428431743/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4953077299/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (996283607/2000000000) := imul_nn (4953077299/10000000000) (996283607/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (3940408659/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7912486013/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7853330023/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15786873683/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1010713/524288) := imul_nn (1008615/524288) (1010713/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (493/256) (1049/524288) (by norm_num) hx5
  have hc5 : (-3494522903/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-864248677/2500000000) := cos_encl2 _ (493/256) (isub (-3494522903/10000000000) (-864248677/2500000000) (imul_py (-695152457/2000000000) (-1737877663/5000000000) pt280.1 hd5.1 (by norm_num)) (imul_px (-9380309/5000000000) (9380309/5000000000) pt280.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9369544187/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383471629/10000000000) := sin_encl2 _ (493/256) (iadd (9369544187/10000000000) (9383471629/10000000000) (imul_nn (9376498523/10000000000) (9376517293/10000000000) pt280.2 hd5.1 (by norm_num)) (imul_nx (-217323/312500000) (217323/312500000) pt280.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1562798759/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-768162687/5000000000) := imul_px (-1562798759/10000000000) (-768162687/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4163925519/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2098208857/5000000000) := imul_nn (4163925519/10000000000) (2098208857/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14198835877/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3572161663/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3974117113/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19983291397/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (562659/262144) := imul_nn (561437/262144) (562659/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4391/2048) (611/262144) (by norm_num) hx6
  have hc6 : (-680400929/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014427/5000000000) := cos_encl2 _ (4391/2048) (isub (-680400929/1250000000) (-2702014427/5000000000) (imul_py (-542362551/1000000000) (-677951347/1250000000) pt281.1 hd6.1 (by norm_num)) (imul_px (-9790961/5000000000) (9790961/5000000000) pt281.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (838878139/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (841408677/1000000000) := sin_encl2 _ (4391/2048) (iadd (838878139/1000000000) (841408677/1000000000) (imul_nn (8401422669/10000000000) (8401445491/10000000000) pt281.2 hd6.1 (by norm_num)) (imul_nx (-12641279/10000000000) (12641279/10000000000) pt281.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2222180859/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1095398683/5000000000) := imul_px (-2222180859/10000000000) (-1095398683/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (850204573/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (858759417/2500000000) := imul_nn (850204573/2500000000) (858759417/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (5988327509/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6048924643/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23271403857/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4683665813/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (609673/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (610935/262144) := imul_nn (609673/262144) (610935/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (149/64) (631/262144) (by norm_num) hx7
  have hc7 : (-688731873/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6852315677/10000000000) := cos_encl2 _ (149/64) (isub (-688731873/1000000000) (-6852315677/10000000000) (imul_py (-1373965431/2000000000) (-1717451813/2500000000) pt282.1 hd7.1 (by norm_num)) (imul_px (-699663/400000000) (699663/400000000) pt282.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7250180331/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5826619/8000000) := sin_encl2 _ (149/64) (iadd (7250180331/10000000000) (5826619/8000000) (imul_nn (3633358257/5000000000) (7266737567/10000000000) pt282.2 hd7.1 (by norm_num)) (imul_nx (-16536183/10000000000) (16536183/10000000000) pt282.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1301581389/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-642579709/2500000000) := imul_px (-1301581389/5000000000) (-642579709/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2719558751/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (550563953/2000000000) := imul_nn (2719558751/10000000000) (550563953/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (117168653/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (190550609/200000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1624435163/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2617114883/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2605847/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2611433/1048576) := imul_nn (2605847/1048576) (2611433/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5095/2048) (2793/1048576) (by norm_num) hx8
  have hc8 : (-7953985673/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921556963/10000000000) := cos_encl2 _ (5095/2048) (isub (-7953985673/10000000000) (-7921556963/10000000000) (imul_py (-3968892699/5000000000) (-3968878619/5000000000) pt283.1 hd8.1 (by norm_num)) (imul_px (-648011/400000000) (648011/400000000) pt283.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1515226053/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103212157/10000000000) := sin_encl2 _ (5095/2048) (iadd (1515226053/2500000000) (6103212157/10000000000) (imul_nn (1520511849/2500000000) (6082068973/10000000000) pt283.2 hd8.1 (by norm_num)) (imul_nx (-1321449/625000000) (1321449/625000000) pt283.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2812159741/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-694508737/2500000000) := imul_px (-2812159741/10000000000) (-694508737/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (425103393/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (86312489/400000000) := imul_nn (425103393/2000000000) (86312489/400000000) hp8 hs8 (by norm_num)
  have hS8 : (6561332499/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3374747751/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28116479573/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5665792211/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2753867/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2759349/1048576) := imul_nn (2753867/1048576) (2759349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (673/256) (2741/1048576) (by norm_num) hx9
  have hc9 : (-545445093/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4350723559/5000000000) := cos_encl2 _ (673/256) (isub (-545445093/625000000) (-4350723559/5000000000) (imul_py (-871429919/1000000000) (-1089283677/1250000000) pt284.1 hd9.1 (by norm_num)) (imul_px (-6411149/5000000000) (6411149/5000000000) pt284.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2441202071/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (492797963/1000000000) := sin_encl2 _ (673/256) (iadd (2441202071/5000000000) (492797963/1000000000) (imul_nn (2452591753/5000000000) (2452600133/5000000000) pt284.2 hd9.1 (by norm_num)) (imul_nx (-5694841/2500000000) (5694841/2500000000) pt284.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-727260471/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2875692963/10000000000) := imul_px (-727260471/2500000000) (-2875692963/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (806779323/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (82133033/500000000) := imul_nn (806779323/5000000000) (82133033/500000000) hp9 hs9 (by norm_num)
  have hS9 : (730458123/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3873802539/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29730038219/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5994324343/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (180359/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (180729/65536) := imul_nn (180359/65536) (180729/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2821/1024) (185/65536) (by norm_num) hx10
  have hc10 : (-1854439121/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9250866129/10000000000) := cos_encl2 _ (2821/1024) (isub (-1854439121/2000000000) (-9250866129/10000000000) (imul_py (-4630774659/5000000000) (-289422263/312500000) pt285.1 hd10.1 (by norm_num)) (imul_px (-10646287/10000000000) (10646287/10000000000) pt285.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3745273417/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3797576857/10000000000) := sin_encl2 _ (2821/1024) (iadd (3745273417/10000000000) (3797576857/10000000000) (imul_nn (3771417623/10000000000) (3771432651/10000000000) pt285.2 hd10.1 (by norm_num)) (imul_nx (-13072103/5000000000) (13072103/5000000000) pt285.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-586425413/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2899185331/10000000000) := imul_px (-586425413/2000000000) (-2899185331/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (293438517/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (300224951/2500000000) := imul_nn (293438517/2500000000) (300224951/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (14403271/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (121827151/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30903792287/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31172521519/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (376445/131072) := imul_nn (375683/131072) (376445/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1469/512) (381/131072) (by norm_num) hx11
  have hc11 : (-1927792337/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4811638479/5000000000) := cos_encl2 _ (1469/512) (isub (-1927792337/2000000000) (-4811638479/5000000000) (imul_py (-9631139667/10000000000) (-300971843/312500000) pt286.1 hd11.1 (by norm_num)) (imul_px (-3911009/5000000000) (3911009/5000000000) pt286.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1331465551/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1359467027/5000000000) := sin_encl2 _ (1469/512) (iadd (1331465551/5000000000) (1359467027/5000000000) (imul_nn (2690926893/10000000000) (2690938263/10000000000) pt286.2 hd11.1 (by norm_num)) (imul_nx (-27995791/10000000000) (27995791/10000000000) pt286.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1453128737/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2874474881/10000000000) := imul_px (-1453128737/5000000000) (-2874474881/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (99427261/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (409894897/5000000000) := imul_nn (99427261/1250000000) (409894897/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-546523481/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1899857673/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (253593683/80000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31992311313/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1557253/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1560315/524288) := imul_nn (1557253/524288) (1560315/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6089/2048) (1531/524288) (by norm_num) hx12
  have hc12 : (-4931678507/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-246338089/250000000) := cos_encl2 _ (6089/2048) (isub (-4931678507/5000000000) (-246338089/250000000) (imul_py (-1232307663/1250000000) (-985841927/1000000000) pt287.1 hd12.1 (by norm_num)) (imul_px (-489571/1000000000) (489571/1000000000) pt287.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (823865523/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (213164323/1250000000) := sin_encl2 _ (6089/2048) (iadd (823865523/5000000000) (213164323/1250000000) (imul_nn (41912981/250000000) (167652639/1000000000) pt287.2 hd12.1 (by norm_num)) (imul_nx (-14394097/5000000000) (14394097/5000000000) pt287.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2847307627/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2816989033/10000000000) := imul_px (-2847307627/10000000000) (-2816989033/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (235532003/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (246141107/5000000000) := imul_nn (235532003/5000000000) (246141107/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-5033401551/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2358423353/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32170274381/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32484593527/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1607345/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1610575/524288) := imul_nn (1607345/524288) (1610575/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6285/2048) (1615/524288) (by norm_num) hx13
  have hc13 : (-9975791331/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-311602073/312500000) := cos_encl2 _ (6285/2048) (isub (-9975791331/10000000000) (-311602073/312500000) (imul_py (-9973552493/10000000000) (-4986752587/5000000000) pt288.1 hd13.1 (by norm_num)) (imul_px (-1119419/5000000000) (1119419/5000000000) pt288.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (69608289/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (378765383/5000000000) := sin_encl2 _ (6285/2048) (iadd (69608289/1000000000) (378765383/5000000000) (imul_nn (726805103/10000000000) (726808553/10000000000) pt288.2 hd13.1 (by norm_num)) (imul_nx (-30722213/10000000000) (30722213/10000000000) pt288.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2766788189/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1368979829/5000000000) := imul_px (-2766788189/10000000000) (-1368979829/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (47783471/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (42020269/2000000000) := imul_nn (47783471/2500000000) (42020269/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-390009487/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1863701591/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6472281653/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4086836859/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3307731/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3314477/1048576) := imul_nn (3307731/1048576) (3314477/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6467/2048) (3373/1048576) (by norm_num) hx14
  have hc14 : (-624951187/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2499532521/2500000000) := cos_encl2 _ (6467/2048) (isub (-624951187/625000000) (-2499532521/2500000000) (imul_py (-2499675101/2500000000) (-312457771/312500000) pt289.1 hd14.1 (by norm_num)) (imul_nx (-129647/2500000000) (129647/2500000000) pt289.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-193378173/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-129050827/10000000000) := sin_encl2 _ (6467/2048) (iadd (-193378173/10000000000) (-129050827/10000000000) (imul_py (-80607459/5000000000) (-80607041/5000000000) pt289.2 hd14.1 (by norm_num)) (imul_nx (-6432651/2000000000) (6432651/2000000000) pt289.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1336202563/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-330588307/1250000000) := imul_px (-1336202563/5000000000) (-330588307/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-51682519/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-17068269/5000000000) := imul_px (-51682519/10000000000) (-17068269/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5236297433/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-504975641/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16154862873/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16330279167/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3394205/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3401059/1048576) := imul_nn (3394205/1048576) (3401059/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1659/512) (3427/1048576) (by norm_num) hx15
  have hc15 : (-1990921423/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2487029179/2500000000) := cos_encl2 _ (1659/512) (isub (-1990921423/2000000000) (-2487029179/2500000000) (imul_py (-995138849/1000000000) (-9951335341/10000000000) pt290.1 hd15.1 (by norm_num)) (imul_nx (-25749/80000000) (25749/80000000) pt290.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-1017341867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-238072379/2500000000) := sin_encl2 _ (1659/512) (iadd (-1017341867/10000000000) (-238072379/2500000000) (imul_py (-492409161/5000000000) (-984813061/10000000000) pt290.2 hd15.1 (by norm_num)) (imul_nx (-6504709/2000000000) (6504709/2000000000) pt290.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2570269963/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1270781577/5000000000) := imul_px (-2570269963/10000000000) (-1270781577/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-26267669/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-60823169/2500000000) := imul_px (-26267669/1000000000) (-60823169/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-13042864829/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-6320537987/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1001470283/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16208632829/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (435245/131072) := imul_nn (434387/131072) (435245/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3397/1024) (429/131072) (by norm_num) hx16
  have hc16 : (-2462902657/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9840109803/10000000000) := cos_encl2 _ (3397/1024) (isub (-2462902657/2500000000) (-9840109803/10000000000) (imul_py (-1969177317/2000000000) (-4922916923/5000000000) pt291.1 hd16.1 (by norm_num)) (imul_nx (-5724043/10000000000) (5724043/10000000000) pt291.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-71243497/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-42915667/250000000) := sin_encl2 _ (3397/1024) (iadd (-71243497/400000000) (-42915667/250000000) (imul_py (-1748861737/10000000000) (-109303273/625000000) pt291.2 hd16.1 (by norm_num)) (imul_nx (-4028211/1250000000) (4028211/1250000000) pt291.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-307862979/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2433526887/10000000000) := imul_px (-307862979/1250000000) (-2433526887/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-445272069/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-212266797/5000000000) := imul_px (-445272069/10000000000) (-212266797/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-15505768661/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-15074602861/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31601776987/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (999772877/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3551081/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3558551/1048576) := imul_nn (3551081/1048576) (3558551/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6943/2048) (3735/1048576) (by norm_num) hx17
  have hc17 : (-1940295639/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9683892291/10000000000) := cos_encl2 _ (6943/2048) (isub (-1940295639/2000000000) (-9683892291/10000000000) (imul_py (-2423178997/2500000000) (-4846327249/5000000000) pt292.1 hd17.1 (by norm_num)) (imul_nx (-8762207/10000000000) (8762207/10000000000) pt292.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2494455441/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-606347359/2500000000) := sin_encl2 _ (6943/2048) (iadd (-2494455441/10000000000) (-606347359/2500000000) (imul_py (-1229965121/5000000000) (-491982927/2000000000) pt292.2 hd17.1 (by norm_num)) (imul_nx (-34525199/10000000000) (34525199/10000000000) pt292.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-588238871/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1161418631/5000000000) := imul_px (-588238871/2500000000) (-1161418631/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-604994671/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-581768651/10000000000) := imul_px (-604994671/10000000000) (-581768651/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3571744829/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-17397440123/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (7749195579/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31410963413/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1815135/524288) := imul_nn (1811361/524288) (1815135/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (7083/2048) (1887/524288) (by norm_num) hx18
  have hc18 : (-9513265327/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9490771923/10000000000) := cos_encl2 _ (7083/2048) (isub (-9513265327/10000000000) (-9490771923/10000000000) (imul_py (-4751024699/5000000000) (-2375496963/2500000000) pt293.1 hd18.1 (by norm_num)) (imul_nx (-11215929/10000000000) (11215929/10000000000) pt293.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-393807049/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082037283/10000000000) := sin_encl2 _ (7083/2048) (iadd (-393807049/1250000000) (-3082037283/10000000000) (imul_py (-311625693/1000000000) (-623247349/2000000000) pt293.2 hd18.1 (by norm_num)) (imul_nx (-17099731/5000000000) (17099731/5000000000) pt293.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2242299427/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2211880293/10000000000) := imul_px (-2242299427/10000000000) (-2211880293/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-742570119/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-35914347/500000000) := imul_px (-742570119/10000000000) (-35914347/500000000) hp18 hs18 (by norm_num)
  have hS18 : (-5025255893/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-612791263/312500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30254212197/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (30692676473/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1845217/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1848863/524288) := imul_nn (1845217/524288) (1848863/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7215/2048) (1823/524288) (by norm_num) hx19
  have hc19 : (-9294547091/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9268608869/10000000000) := cos_encl2 _ (7215/2048) (isub (-9294547091/10000000000) (-9268608869/10000000000) (imul_py (-1856321207/2000000000) (-371261997/400000000) pt294.1 hd19.1 (by norm_num)) (imul_nx (-50551/39062500) (50551/39062500) pt294.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-187703613/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1844751839/5000000000) := sin_encl2 _ (7215/2048) (iadd (-187703613/500000000) (-1844751839/5000000000) (imul_py (-3721799219/10000000000) (-3721776719/10000000000) pt294.2 hd19.1 (by norm_num)) (imul_nx (-32273041/10000000000) (32273041/10000000000) pt294.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2132316827/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-210204669/1000000000) := imul_px (-2132316827/10000000000) (-210204669/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-430621921/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-104593757/1250000000) := imul_px (-430621921/5000000000) (-104593757/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-22233340399/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10855683553/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (5878593671/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29855926417/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1881203/524288) := imul_nn (1877389/524288) (1881203/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7341/2048) (1907/524288) (by norm_num) hx20
  have hc20 : (-1131349941/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4509782411/5000000000) := cos_encl2 _ (7341/2048) (isub (-1131349941/1250000000) (-4509782411/5000000000) (imul_py (-451760603/500000000) (-903515229/1000000000) pt295.1 hd20.1 (by norm_num)) (imul_nx (-3896867/2500000000) (3896867/2500000000) pt295.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-172731909/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4252541571/10000000000) := sin_encl2 _ (7341/2048) (iadd (-172731909/400000000) (-4252541571/10000000000) (imul_py (-4285433823/10000000000) (-4285405473/10000000000) pt295.2 hd20.1 (by norm_num)) (imul_nx (-16431951/5000000000) (16431951/5000000000) pt295.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-252977703/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1993371277/10000000000) := imul_px (-252977703/1250000000) (-1993371277/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-482800679/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-939834059/10000000000) := imul_px (-482800679/5000000000) (-939834059/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-24257162023/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-23704738383/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (28427366997/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14458046179/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1907813/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1911707/524288) := imul_nn (1907813/524288) (1911707/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1865/512) (1947/524288) (by norm_num) hx21
  have hc21 : (-8788932849/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8753200183/10000000000) := cos_encl2 _ (1865/512) (isub (-8788932849/10000000000) (-8753200183/10000000000) (imul_py (-8771096757/10000000000) (-350841451/400000000) pt296.1 hd21.1 (by norm_num)) (imul_nx (-4459023/2500000000) (4459023/2500000000) pt296.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1208868449/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-596286981/1250000000) := sin_encl2 _ (1865/512) (iadd (-1208868449/2500000000) (-596286981/1250000000) (imul_py (-2401450691/5000000000) (-2401434131/5000000000) pt296.2 hd21.1 (by norm_num)) (imul_nx (-16286207/5000000000) (16286207/5000000000) pt296.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-4794759/25000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-18875219/100000000) := imul_px (-4794759/25000000) (-18875219/100000000) hp21 hc21 (by norm_num)
  have hi21 : (-1055187559/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-205731337/2000000000) := imul_px (-1055187559/10000000000) (-205731337/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-26175065623/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-25592260283/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13686089719/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (27887435673/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3873941/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3881835/1048576) := imul_nn (3873941/1048576) (3881835/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3787/1024) (3947/1048576) (by norm_num) hx22
  have hc22 : (-851018843/1000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2117588223/2500000000) := cos_encl2 _ (3787/1024) (isub (-851018843/1000000000) (-2117588223/2500000000) (imul_py (-132660949/156250000) (-4245120293/5000000000) pt297.1 hd22.1 (by norm_num)) (imul_nx (-9943847/5000000000) (9943847/5000000000) pt297.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-531540401/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1312862251/2500000000) := sin_encl2 _ (3787/1024) (iadd (-531540401/1000000000) (-1312862251/2500000000) (imul_py (-5283445223/10000000000) (-5283407791/10000000000) pt297.2 hd22.1 (by norm_num)) (imul_nx (-31958787/10000000000) (31958787/10000000000) pt297.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-907189777/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1784210391/10000000000) := imul_px (-907189777/5000000000) (-1784210391/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-226649749/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1106174677/10000000000) := imul_px (-226649749/2000000000) (-1106174677/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-27989445177/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13688235337/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (26238930693/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6695315249/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3929733/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3937659/1048576) := imul_nn (3929733/1048576) (3937659/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7683/2048) (3963/1048576) (by norm_num) hx23
  have hc23 : (-1027357419/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-31935573/39062500) := cos_encl2 _ (7683/2048) (isub (-1027357419/1250000000) (-31935573/39062500) (imul_py (-8197212293/10000000000) (-8197153747/10000000000) pt298.1 hd23.1 (by norm_num)) (imul_nx (-21647059/10000000000) (21647059/10000000000) pt298.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5758607601/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5696605419/10000000000) := sin_encl2 _ (7683/2048) (iadd (-5758607601/10000000000) (-5696605419/10000000000) (imul_py (-1431906741/2500000000) (-715948257/1250000000) pt298.2 hd23.1 (by norm_num)) (imul_nx (-30980637/10000000000) (30980637/10000000000) pt298.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-856875967/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-841978877/5000000000) := imul_px (-856875967/5000000000) (-841978877/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-240150719/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1173363711/10000000000) := imul_px (-240150719/2000000000) (-1173363711/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-29703197111/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-7265107107/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12519088549/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (5121579457/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (62239/16384) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (62369/16384) := imul_nn (62239/16384) (62369/16384) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1947/512) (65/16384) (by norm_num) hx24
  have hc24 : (-7917276943/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1573699021/2000000000) := cos_encl2 _ (1947/512) (isub (-7917276943/10000000000) (-1573699021/2000000000) (imul_py (-3946458541/5000000000) (-3946427483/5000000000) pt299.1 hd24.1 (by norm_num)) (imul_nx (-24359861/10000000000) (24359861/10000000000) pt299.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-3085748743/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-6108822257/10000000000) := sin_encl2 _ (1947/512) (iadd (-3085748743/5000000000) (-6108822257/10000000000) (imul_py (-6140184033/10000000000) (-614013571/1000000000) pt299.2 hd24.1 (by norm_num)) (imul_nx (-31313453/10000000000) (31313453/10000000000) pt299.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-202013549/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-793166409/5000000000) := imul_px (-202013549/1250000000) (-793166409/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1259752431/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-615786443/5000000000) := imul_px (-1259752431/10000000000) (-615786443/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-31319305503/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-15323380623/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23778424667/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24376324399/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (4034461/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4042851/1048576) := imul_nn (4034461/1048576) (4042851/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (493/128) (4195/1048576) (by norm_num) hx25
  have hc25 : (-7609892071/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7557677853/10000000000) := cos_encl2 _ (493/128) (isub (-7609892071/10000000000) (-7557677853/10000000000) (imul_py (-1895953827/2500000000) (-947969327/1250000000) pt300.1 hd25.1 (by norm_num)) (imul_nx (-26076763/10000000000) (26076763/10000000000) pt300.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-654844933/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3243858287/5000000000) := sin_encl2 _ (493/128) (iadd (-654844933/1000000000) (-3243858287/5000000000) (imul_py (-3259054517/5000000000) (-651805687/1000000000) pt300.2 hd25.1 (by norm_num)) (imul_nx (-3792537/1250000000) (3792537/1250000000) pt300.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-304395937/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-149264761/1000000000) := imul_px (-304395937/2000000000) (-149264761/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1309690959/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-2050127/16000000) := imul_px (-1309690959/10000000000) (-2050127/16000000) hp25 hs25 (by norm_num)
  have hS25 : (-8210321297/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-4017426107/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (5617183427/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (1443437189/625000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1020905/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1022999/262144) := imul_nn (1020905/262144) (1022999/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (499/128) (1047/262144) (by norm_num) hx26
  have hc26 : (-3648742243/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7242578573/10000000000) := cos_encl2 _ (499/128) (isub (-3648742243/5000000000) (-7242578573/10000000000) (imul_py (-7270060523/10000000000) (-908750317/1250000000) pt301.1 hd26.1 (by norm_num)) (imul_nx (-27423963/10000000000) (27423963/10000000000) pt301.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1723836761/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6837219207/10000000000) := sin_encl2 _ (499/128) (iadd (-1723836761/2500000000) (-6837219207/10000000000) (imul_py (-6866310509/10000000000) (-3433127871/5000000000) pt301.2 hd26.1 (by norm_num)) (imul_nx (-5807307/2000000000) (5807307/2000000000) pt301.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-357788857/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-28048453/200000000) := imul_px (-357788857/2500000000) (-28048453/200000000) hp26 hc26 (by norm_num)
  have hi26 : (-676144867/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-330982639/2500000000) := imul_px (-676144867/5000000000) (-330982639/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-4284055077/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-16770915753/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (10558221987/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (5442766117/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4130801/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4139023/1048576) := imul_nn (4130801/1048576) (4139023/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2019/512) (4111/1048576) (by norm_num) hx27
  have hc27 : (-6982555099/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-346307827/500000000) := cos_encl2 _ (2019/512) (isub (-6982555099/10000000000) (-346307827/500000000) (imul_py (-434648909/625000000) (-1390865819/2000000000) pt302.1 hd27.1 (by norm_num)) (imul_nx (-5634511/2000000000) (5634511/2000000000) pt302.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1442624723/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1431707661/2000000000) := sin_encl2 _ (2019/512) (iadd (-1442624723/2000000000) (-1431707661/2000000000) (imul_py (-3592929287/5000000000) (-3592901673/5000000000) pt302.2 hd27.1 (by norm_num)) (imul_nx (-27265041/10000000000) (27265041/10000000000) pt302.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1343794303/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-328971893/2500000000) := imul_px (-1343794303/10000000000) (-328971893/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-694083633/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1360037351/10000000000) := imul_px (-694083633/5000000000) (-1360037351/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-35616234919/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-17428859539/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (4932069177/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (20411027117/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4176265/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4184695/1048576) := imul_nn (4176265/1048576) (4184695/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8165/2048) (4215/1048576) (by norm_num) hx28
  have hc28 : (-6665711497/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6605512999/10000000000) := cos_encl2 _ (8165/2048) (isub (-6665711497/10000000000) (-6605512999/10000000000) (imul_py (-3317819527/5000000000) (-3317792721/5000000000) pt303.1 hd28.1 (by norm_num)) (imul_nx (-30072443/10000000000) (30072443/10000000000) pt303.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7507869577/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3727231041/5000000000) := sin_encl2 _ (8165/2048) (iadd (-7507869577/10000000000) (-3727231041/5000000000) (imul_py (-7481196051/10000000000) (-935141951/1250000000) pt303.2 hd28.1 (by norm_num)) (imul_nx (-13336763/5000000000) (13336763/5000000000) pt303.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-62985097/500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1232180239/10000000000) := imul_px (-62985097/500000000) (-1232180239/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-177356871/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1390541639/10000000000) := imul_px (-177356871/1250000000) (-1390541639/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-36875936859/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-36089899317/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (915471087/500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (9510242739/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (1055065/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1057191/262144) := imul_nn (1055065/262144) (1057191/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8251/2048) (1063/262144) (by norm_num) hx29
  have hc29 : (-6347169249/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-15710597/25000000) := cos_encl2 _ (8251/2048) (isub (-6347169249/10000000000) (-15710597/25000000) (imul_py (-1578932497/2500000000) (-6315678061/10000000000) pt304.1 hd29.1 (by norm_num)) (imul_nx (-31439261/10000000000) (31439261/10000000000) pt304.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-486173413/625000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7727489999/10000000000) := sin_encl2 _ (8251/2048) (iadd (-486173413/625000000) (-7727489999/10000000000) (imul_py (-484572761/625000000) (-7753100431/10000000000) pt304.2 hd29.1 (by norm_num)) (imul_nx (-400163/156250000) (400163/156250000) pt304.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1178640573/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1151704063/10000000000) := imul_px (-1178640573/10000000000) (-1151704063/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1444483203/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-283241357/2000000000) := imul_px (-1444483203/10000000000) (-283241357/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-4756822179/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-1862080169/500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (16864938537/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (17604278693/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (2131339/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2135669/524288) := imul_nn (2131339/524288) (2135669/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4167/1024) (2165/524288) (by norm_num) hx30
  have hc30 : (-23552583/39062500) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-5963317367/10000000000) := cos_encl2 _ (4167/1024) (isub (-23552583/39062500) (-5963317367/10000000000) (imul_py (-5996414871/10000000000) (-187386367/312500000) pt305.1 hd30.1 (by norm_num)) (imul_nx (-33046377/10000000000) (33046377/10000000000) pt305.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-250857789/312500000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1595571541/2000000000) := sin_encl2 _ (4167/1024) (iadd (-250857789/312500000) (-1595571541/2000000000) (imul_py (-8002687593/10000000000) (-50016371/62500000) pt305.2 hd30.1 (by norm_num)) (imul_nx (-4952331/2000000000) (4952331/2000000000) pt305.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1100824859/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-268594369/2500000000) := imul_px (-1100824859/10000000000) (-268594369/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-1465606183/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-8983287/62500000) := imul_px (-1465606183/10000000000) (-8983287/62500000) hp30 hs30 (by norm_num)
  have hS30 : (-39155402291/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-4789497607/1250000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (7699666177/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (16166952773/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4304077/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4312883/1048576) := imul_nn (4304077/1048576) (4312883/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8415/2048) (4403/1048576) (by norm_num) hx31
  have hc31 : (-1427467071/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-28203363/50000000) := cos_encl2 _ (8415/2048) (isub (-1427467071/2500000000) (-28203363/50000000) (imul_py (-5675295459/10000000000) (-227009817/400000000) pt306.1 hd31.1 (by norm_num)) (imul_nx (-1382913/400000000) (1382913/400000000) pt306.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8257361041/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8209627003/10000000000) := sin_encl2 _ (8415/2048) (iadd (-8257361041/10000000000) (-8209627003/10000000000) (imul_py (-2058382579/2500000000) (-128647777/156250000) pt306.2 hd31.1 (by norm_num)) (imul_nx (-953229/400000000) (953229/400000000) pt306.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1025523317/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-124949359/1250000000) := imul_px (-1025523317/10000000000) (-124949359/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-296613367/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1454844419/10000000000) := imul_px (-296613367/2000000000) (-1454844419/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-5022615701/1250000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-2457223483/625000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (13916265519/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (7356054177/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (1085855/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1088097/262144) := imul_nn (1085855/262144) (1088097/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2123/512) (1121/262144) (by norm_num) hx32
  have hc32 : (-2698946187/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2662825463/5000000000) := cos_encl2 _ (2123/512) (isub (-2698946187/5000000000) (-2662825463/5000000000) (imul_py (-5361796163/10000000000) (-5361747137/10000000000) pt307.1 hd32.1 (by norm_num)) (imul_nx (-36096211/10000000000) (36096211/10000000000) pt307.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-2115991917/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-168360669/200000000) := sin_encl2 _ (2123/512) (iadd (-2115991917/2500000000) (-168360669/200000000) (imul_py (-8441039149/10000000000) (-8440961969/10000000000) pt307.2 hd32.1 (by norm_num)) (imul_nx (-22928519/10000000000) (22928519/10000000000) pt307.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-238555571/2500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-185758103/2000000000) := imul_px (-238555571/2500000000) (-185758103/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1496233343/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1468100281/10000000000) := imul_px (-1496233343/10000000000) (-1468100281/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-10283786973/2500000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40244366243/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (776252011/625000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (13244008073/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (2191219/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2195597/524288) := imul_nn (2191219/524288) (2195597/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (1071/256) (2189/524288) (by norm_num) hx33
  have hc33 : (-2540492057/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-500884173/1000000000) := cos_encl2 _ (1071/256) (isub (-2540492057/5000000000) (-500884173/1000000000) (imul_py (-5044934909/10000000000) (-1008978187/2000000000) pt308.1 hd33.1 (by norm_num)) (imul_nx (-7209841/2000000000) (7209841/2000000000) pt308.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4327609249/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4306508077/5000000000) := sin_encl2 _ (1071/256) (iadd (-4327609249/5000000000) (-4306508077/5000000000) (imul_py (-1726830991/2000000000) (-8634079697/10000000000) pt308.2 hd33.1 (by norm_num)) (imul_nx (-21063543/10000000000) (21063543/10000000000) pt308.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-442243291/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-860098737/10000000000) := imul_px (-442243291/5000000000) (-860098737/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-11770949/78125000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1478993491/10000000000) := imul_px (-11770949/78125000) (-1478993491/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-21009817237/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-2055223249/500000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (682084419/625000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (5882507291/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4419855/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4428529/1048576) := imul_nn (4419855/1048576) (4428529/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8641/2048) (4337/1048576) (by norm_num) hx34
  have hc34 : (-2385233831/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-939512421/2000000000) := cos_encl2 _ (8641/2048) (isub (-2385233831/5000000000) (-939512421/2000000000) (imul_py (-4734035131/10000000000) (-1183498659/2500000000) pt309.1 hd34.1 (by norm_num)) (imul_nx (-36432531/10000000000) (36432531/10000000000) pt309.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4414018593/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-878880109/1000000000) := sin_encl2 _ (8641/2048) (iadd (-4414018593/5000000000) (-878880109/1000000000) (imul_py (-8808456811/10000000000) (-1761676293/2000000000) pt309.2 hd34.1 (by norm_num)) (imul_nx (-156643/80000000) (156643/80000000) pt309.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-818129079/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-158920649/2000000000) := imul_px (-818129079/10000000000) (-158920649/2000000000) hp34 hc34 (by norm_num)
  have hi34 : (-756998521/5000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-297329113/2000000000) := imul_px (-756998521/5000000000) (-297329113/2000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42837763553/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-1675962729/400000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (4699676831/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (10278369017/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (2228081/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2232463/524288) := imul_nn (2228081/524288) (2232463/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (1089/256) (2191/524288) (by norm_num) hx35
  have hc35 : (-4463354581/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4388367637/10000000000) := cos_encl2 _ (1089/256) (isub (-4463354581/10000000000) (-4388367637/10000000000) (imul_py (-4425880433/10000000000) (-885168357/2000000000) pt310.1 hd35.1 (by norm_num)) (imul_nx (-9368537/2500000000) (9368537/2500000000) pt310.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2246436577/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4474338243/5000000000) := sin_encl2 _ (1089/256) (iadd (-2246436577/2500000000) (-4474338243/5000000000) (imul_py (-8967250549/10000000000) (-1793434449/2000000000) pt310.2 hd35.1 (by norm_num)) (imul_nx (-18495759/10000000000) (18495759/10000000000) pt310.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-188611349/2500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-731538293/10000000000) := imul_px (-188611349/2500000000) (-731538293/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-15188699/100000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-298347817/2000000000) := imul_px (-15188699/100000000) (-298347817/2000000000) hp35 hs35 (by norm_num)
  have hS35 : (-43592208949/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-21315303259/5000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (3940241881/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (2196657483/2500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have e1 := imul_nx (5287194363/2500000000) (871844179/400000000) hM hS35 (by norm_num)
  have e2 := imul_nn (4709820373/5000000000) (2104672451/2000000000) hT hI35 (by norm_num)
  have e3 := icmul (-1320279443/500000000) (-5120768051/2000000000) (((35:ℕ)):ℝ) (by positivity) hr35 (by norm_num)
  have hPR : (2081414669/5000000000) ≤ PRe 35 σ t ∧ PRe 35 σ t ≤ (268625059/400000000) := iadd (2081414669/5000000000) (268625059/400000000) (iadd (15284209099/5000000000) (3231946673/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-104416963/20000000) (-50956896853/10000000000) hT hS35 (by norm_num)
  have f2 := imul_py (-2196657483/5000000000) (-3909458741/10000000000) hM hI35 (by norm_num)
  have f3 := icmul (-106320893/20000000) (-2088434719/400000000) (((35:ℕ)):ℝ) (by positivity) hi35 (by norm_num)
  have hPI : (122245163/312500000) ≤ PIm 35 σ t ∧ PIm 35 σ t ≤ (6596864613/10000000000) := isub (122245163/312500000) (6596864613/10000000000) (isub (-48299022759/10000000000) (-46563581887/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2081414669/5000000000)^2 ≤ PRe 35 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (122245163/312500000)^2 ≤ PIm 35 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 35 σ t (1/2) (129/256) (1533/1280) (1417935/8388608) (2081414669/5000000000) (122245163/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp35.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (1533/1280) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨36, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1533/1280) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (870477/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872371/1048576) := imul_nn (870477/1048576) (872371/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (851/1024) (947/1048576) (by norm_num) hx2
  have hc2 : (3367148663/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6747641881/10000000000) := cos_encl2 _ (851/1024) (isub (3367148663/5000000000) (6747641881/10000000000) (imul_nn (1685242057/2500000000) (6740970979/10000000000) pt311.1 hd2.1 (by norm_num)) (imul_px (-3335451/5000000000) (3335451/5000000000) pt311.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7380336451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7392515407/10000000000) := sin_encl2 _ (851/1024) (iadd (7380336451/10000000000) (7392515407/10000000000) (imul_nn (3693212211/5000000000) (1846606859/2500000000) pt311.2 hd2.1 (by norm_num)) (imul_px (-6087971/10000000000) (6087971/10000000000) pt311.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4748990459/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (596413057/1250000000) := imul_nn (4748990459/10000000000) (596413057/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1040914759/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5227299007/10000000000) := imul_nn (1040914759/2000000000) (5227299007/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14748990459/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1846413057/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1040914759/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5227299007/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1379353/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1382375/1048576) := imul_nn (1379353/1048576) (1382375/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2697/2048) (1511/1048576) (by norm_num) hx3
  have hc3 : (2497875007/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (631443419/2500000000) := cos_encl2 _ (2697/2048) (isub (2497875007/10000000000) (631443419/2500000000) (imul_nn (2511823037/10000000000) (1255912823/5000000000) pt312.1 hd3.1 (by norm_num)) (imul_px (-1394803/1000000000) (1394803/1000000000) pt312.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1935153539/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841508419/5000000000) := sin_encl2 _ (2697/2048) (iadd (1935153539/2000000000) (4841508419/5000000000) (imul_nn (9679387241/10000000000) (2419849323/2500000000) pt312.2 hd3.1 (by norm_num)) (imul_px (-1809773/5000000000) (1809773/5000000000) pt312.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (11218537/78125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (729128269/5000000000) := imul_nn (11218537/78125000) (729128269/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1112476691/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (559049401/1000000000) := imul_nn (1112476691/2000000000) (559049401/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (3236992639/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8114780497/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (43067829/40000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10817793017/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1740955/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1744741/1048576) := imul_nn (1740955/1048576) (1744741/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (851/512) (1893/1048576) (by norm_num) hx4
  have hc4 : (-929839897/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-446941361/5000000000) := cos_encl2 _ (851/512) (isub (-929839897/10000000000) (-446941361/5000000000) (imul_py (-911862053/10000000000) (-455930283/5000000000) pt313.1 hd4.1 (by norm_num)) (imul_px (-4494461/2500000000) (4494461/2500000000) pt313.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4978338089/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9959984787/10000000000) := sin_encl2 _ (851/512) (iadd (4978338089/5000000000) (9959984787/10000000000) (imul_nn (155598787/156250000) (9958338597/10000000000) pt313.2 hd4.1 (by norm_num)) (imul_nx (-164619/1000000000) (164619/1000000000) pt313.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-23246003/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-444527477/10000000000) := imul_px (-23246003/500000000) (-444527477/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2475725301/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4979993581/10000000000) := imul_nn (2475725301/5000000000) (4979993581/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3144008627/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15785033517/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3929601963/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7898893299/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1010341/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012571/524288) := imul_nn (1010341/524288) (1012571/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3951/2048) (1115/524288) (by norm_num) hx5
  have hc5 : (-1763853081/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-348786703/1000000000) := cos_encl2 _ (3951/2048) (isub (-1763853081/5000000000) (-348786703/1000000000) (imul_py (-3507790563/10000000000) (-3507782629/10000000000) pt314.1 hd5.1 (by norm_num)) (imul_px (-19915599/10000000000) (19915599/10000000000) pt314.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9357101323/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (36609541/39062500) := sin_encl2 _ (3951/2048) (iadd (9357101323/10000000000) (36609541/39062500) (imul_nn (234114033/250000000) (9364582499/10000000000) pt314.2 hd5.1 (by norm_num)) (imul_nx (-7459997/10000000000) (7459997/10000000000) pt314.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1577638769/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-387511341/2500000000) := imul_px (-1577638769/10000000000) (-387511341/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4158395777/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (261956653/625000000) := imul_nn (4158395777/10000000000) (261956653/625000000) hp5 hs5 (by norm_num)
  have hS5 : (7071202183/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14234988153/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19876803629/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9994546523/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (562505/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563639/262144) := imul_nn (562505/262144) (563639/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4399/2048) (567/262144) (by norm_num) hx6
  have hc6 : (-5474527999/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-679782953/1250000000) := cos_encl2 _ (4399/2048) (isub (-5474527999/10000000000) (-679782953/1250000000) (imul_py (-2728201097/5000000000) (-5456389429/10000000000) pt315.1 hd6.1 (by norm_num)) (imul_px (-3625161/2000000000) (3625161/2000000000) pt315.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8368373971/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1678399449/2000000000) := sin_encl2 _ (4399/2048) (iadd (8368373971/10000000000) (1678399449/2000000000) (imul_nn (4190087903/5000000000) (838019541/1000000000) pt315.2 hd6.1 (by norm_num)) (imul_nx (-2360367/2000000000) (2360367/2000000000) pt315.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2234967431/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-275584521/1250000000) := imul_px (-2234967431/10000000000) (-275584521/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3392545109/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1713009827/5000000000) := imul_nn (3392545109/10000000000) (1713009827/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2381487387/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2406062397/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11634674369/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (234151127/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2443739/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448933/1048576) := imul_nn (2443739/1048576) (2448933/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2389/1024) (2597/1048576) (by norm_num) hx7
  have hc7 : (-6923141417/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6887291877/10000000000) := cos_encl2 _ (2389/1024) (isub (-6923141417/10000000000) (-6887291877/10000000000) (imul_py (-6905227237/10000000000) (-6905206057/10000000000) pt316.1 hd7.1 (by norm_num)) (imul_px (-895709/500000000) (895709/500000000) pt316.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (225499459/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7250209119/10000000000) := sin_encl2 _ (2389/1024) (iadd (225499459/312500000) (7250209119/10000000000) (imul_nn (7233084811/10000000000) (1808276749/2500000000) pt316.2 hd7.1 (by norm_num)) (imul_nx (-17102123/10000000000) (17102123/10000000000) pt316.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1308351243/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1291719243/5000000000) := imul_px (-1308351243/5000000000) (-1291719243/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2706731139/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (548064501/2000000000) := imul_nn (2706731139/10000000000) (548064501/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (9290734449/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9446873499/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25976079877/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5231087041/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2610977/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2610977/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5105/2048) (2783/1048576) (by norm_num) hx8
  have hc8 : (-7983427467/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3975660491/5000000000) := cos_encl2 _ (5105/2048) (isub (-7983427467/10000000000) (-3975660491/5000000000) (imul_py (-248980883/312500000) (-7967360193/10000000000) pt317.1 hd8.1 (by norm_num)) (imul_px (-16039211/10000000000) (16039211/10000000000) pt317.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6022070569/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6064383957/10000000000) := sin_encl2 _ (5105/2048) (iadd (6022070569/10000000000) (6064383957/10000000000) (imul_nn (302160831/500000000) (3021618953/5000000000) pt317.2 hd8.1 (by norm_num)) (imul_nx (-21146051/10000000000) (21146051/10000000000) pt317.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2822568991/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2788472983/10000000000) := imul_px (-2822568991/10000000000) (-2788472983/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2111898277/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2144084377/10000000000) := imul_nn (2111898277/10000000000) (2144084377/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3234082729/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1664600129/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14043989077/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14149759791/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (689837/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (691283/262144) := imul_nn (689837/262144) (691283/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5395/2048) (723/262144) (by norm_num) hx9
  have hc9 : (-4376959521/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-349083481/400000000) := cos_encl2 _ (5395/2048) (isub (-4376959521/5000000000) (-349083481/400000000) (imul_py (-1092564957/1250000000) (-8740486411/10000000000) pt318.1 hd9.1 (by norm_num)) (imul_px (-6699693/5000000000) (6699693/5000000000) pt318.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2417099679/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4882431001/10000000000) := sin_encl2 _ (5395/2048) (iadd (2417099679/5000000000) (4882431001/10000000000) (imul_nn (242915297/500000000) (4858324419/10000000000) pt318.2 hd9.1 (by norm_num)) (imul_nx (-12053291/5000000000) (12053291/5000000000) pt318.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1458987203/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1442083277/5000000000) := imul_px (-1458987203/5000000000) (-1442083277/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (319525543/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1627477777/10000000000) := imul_nn (319525543/2000000000) (1627477777/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (887547763/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1887116981/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29685605869/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29926997359/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2891349/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2897323/1048576) := imul_nn (2891349/1048576) (2897323/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5653/2048) (2987/1048576) (by norm_num) hx10
  have hc10 : (-290383559/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2317758287/2500000000) := cos_encl2 _ (5653/2048) (isub (-290383559/312500000) (-2317758287/2500000000) (imul_py (-2320418087/2500000000) (-72512771/78125000) pt319.1 hd10.1 (by norm_num)) (imul_px (-530077/500000000) (530077/500000000) pt319.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3695178733/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1874036923/5000000000) := sin_encl2 _ (5653/2048) (iadd (3695178733/10000000000) (1874036923/5000000000) (imul_nn (3721618739/10000000000) (46520423/125000000) pt319.2 hd10.1 (by norm_num)) (imul_nx (-13220003/5000000000) (13220003/5000000000) pt319.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1469238189/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-726376399/2500000000) := imul_px (-1469238189/5000000000) (-726376399/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1158054589/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (118524557/1000000000) := imul_nn (1158054589/10000000000) (118524557/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (305857337/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (434364183/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15421830229/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31112242929/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (3011037/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3017251/1048576) := imul_nn (3011037/1048576) (3017251/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5887/2048) (3107/1048576) (by norm_num) hx11
  have hc11 : (-9653273991/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9637591577/10000000000) := cos_encl2 _ (5887/2048) (isub (-9653273991/10000000000) (-9637591577/10000000000) (imul_py (-2411363489/2500000000) (-2411352903/2500000000) pt320.1 hd11.1 (by norm_num)) (imul_px (-1564007/2000000000) (1564007/2000000000) pt320.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1305289119/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2667750061/10000000000) := sin_encl2 _ (5887/2048) (iadd (1305289119/5000000000) (2667750061/10000000000) (imul_nn (659789589/2500000000) (2639169943/10000000000) pt320.2 hd11.1 (by norm_num)) (imul_nx (-14290059/5000000000) (14290059/5000000000) pt320.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1455286399/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2878750661/10000000000) := imul_px (-1455286399/5000000000) (-2878750661/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (194945069/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (402178617/5000000000) := imul_nn (194945069/2500000000) (402178617/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-574714531/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-402004459/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15811720367/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31916600163/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3120629/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3126795/1048576) := imul_nn (3120629/1048576) (3126795/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6101/2048) (3083/1048576) (by norm_num) hx12
  have hc12 : (-4936437389/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863313393/10000000000) := cos_encl2 _ (6101/2048) (isub (-4936437389/5000000000) (-9863313393/10000000000) (imul_py (-9868115413/10000000000) (-4934036379/5000000000) pt321.1 hd12.1 (by norm_num)) (imul_px (-951873/2000000000) (951873/2000000000) pt321.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (794856253/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (102984221/625000000) := sin_encl2 _ (6101/2048) (iadd (794856253/5000000000) (102984221/625000000) (imul_nn (809363261/5000000000) (20234169/125000000) pt321.2 hd12.1 (by norm_num)) (imul_nx (-28334/9765625) (28334/9765625) pt321.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-285005517/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2819787813/10000000000) := imul_px (-285005517/1000000000) (-2819787813/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (454477291/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (118916007/2500000000) := imul_nn (454477291/10000000000) (118916007/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-2574456647/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1207452527/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1283116721/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32392264191/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1610337/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1610337/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6297/2048) (1695/524288) (by norm_num) hx13
  have hc13 : (-9979800677/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-997542699/1000000000) := cos_encl2 _ (6297/2048) (isub (-9979800677/10000000000) (-997542699/1000000000) (imul_py (-4988819953/5000000000) (-9977587761/10000000000) pt322.1 hd13.1 (by norm_num)) (imul_px (-2160771/10000000000) (2160771/10000000000) pt322.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (318048431/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (350307449/5000000000) := sin_encl2 _ (6297/2048) (iadd (318048431/5000000000) (350307449/5000000000) (imul_nn (668354133/10000000000) (668357627/10000000000) pt322.2 hd13.1 (by norm_num)) (imul_nx (-32257271/10000000000) (32257271/10000000000) pt322.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1383950091/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2739102111/10000000000) := imul_px (-1383950091/5000000000) (-2739102111/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (5458207/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (38863143/2000000000) := imul_nn (5458207/312500000) (38863143/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1979203369/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-7568912219/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32252580649/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16293289953/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3313793/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3313793/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6479/2048) (3455/1048576) (by norm_num) hx14
  have hc14 : (-79986467/80000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9996805657/10000000000) := cos_encl2 _ (6479/2048) (isub (-79986467/80000000) (-9996805657/10000000000) (imul_py (-1249698019/1250000000) (-249938247/250000000) pt323.1 hd14.1 (by norm_num)) (imul_nx (-724223/10000000000) (724223/10000000000) pt323.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-126369719/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186855267/10000000000) := sin_encl2 _ (6479/2048) (iadd (-126369719/5000000000) (-186855267/10000000000) (imul_py (-4395959/200000000) (-43959351/2000000000) pt323.2 hd14.1 (by norm_num)) (imul_nx (-2058843/625000000) (2058843/625000000) pt323.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1336080877/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2644356119/10000000000) := imul_px (-1336080877/5000000000) (-2644356119/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-67547493/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1977079/400000000) := imul_px (-67547493/10000000000) (-1977079/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-1058897523/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5106634169/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8046258289/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32537152931/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (850215/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851929/262144) := imul_nn (850215/262144) (851929/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6649/2048) (857/262144) (by norm_num) hx15
  have hc15 : (-4974181383/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941457609/10000000000) := cos_encl2 _ (6649/2048) (isub (-4974181383/5000000000) (-9941457609/10000000000) (imul_py (-248623419/250000000) (-1988976723/2000000000) pt324.1 hd15.1 (by norm_num)) (imul_nx (-1713003/5000000000) (1713003/5000000000) pt324.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-540238997/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-126931063/1250000000) := sin_encl2 _ (6649/2048) (iadd (-540238997/5000000000) (-126931063/1250000000) (imul_py (-20959321/200000000) (-8187191/78125000) pt324.2 hd15.1 (by norm_num)) (imul_nx (-4063993/1250000000) (4063993/1250000000) pt324.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1284328839/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1269930937/5000000000) := imul_px (-1284328839/5000000000) (-1269930937/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-278978377/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-259428651/10000000000) := imul_px (-278978377/10000000000) (-259428651/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-3289408227/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3188282553/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31906054779/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (806943107/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (870411/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (872181/262144) := imul_nn (870411/262144) (872181/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6807/2048) (885/262144) (by norm_num) hx16
  have hc16 : (-2460175543/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4914208019/5000000000) := cos_encl2 _ (6807/2048) (isub (-2460175543/2500000000) (-4914208019/5000000000) (imul_py (-1229323391/1250000000) (-4917265541/5000000000) pt325.1 hd16.1 (by norm_num)) (imul_nx (-1528761/2500000000) (1528761/2500000000) pt325.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1844526023/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1778112427/10000000000) := sin_encl2 _ (6807/2048) (iadd (-1844526023/10000000000) (-1778112427/10000000000) (imul_py (-1811324387/10000000000) (-1811314063/10000000000) pt325.2 hd16.1 (by norm_num)) (imul_nx (-8300409/2500000000) (8300409/2500000000) pt325.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2460176717/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1215317469/5000000000) := imul_px (-2460176717/10000000000) (-1215317469/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-230565863/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-219869721/5000000000) := imul_px (-230565863/5000000000) (-219869721/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-124942477/80000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-303675303/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31444923053/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (15918992419/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (222371/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (222371/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1739/512) (221/65536) (by norm_num) hx17
  have hc17 : (-1210676087/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348337/10000000000) := cos_encl2 _ (1739/512) (isub (-1210676087/1250000000) (-9668348337/10000000000) (imul_py (-2419226507/2500000000) (-1935370201/2000000000) pt326.1 hd17.1 (by norm_num)) (imul_nx (-2125667/2500000000) (2125667/2500000000) pt326.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2554038689/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2488759573/10000000000) := sin_encl2 _ (1739/512) (iadd (-2554038689/10000000000) (-2488759573/10000000000) (imul_py (-25214063/100000000) (-1260695981/5000000000) pt326.2 hd17.1 (by norm_num)) (imul_nx (-32632389/10000000000) (32632389/10000000000) pt326.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-293632257/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-463821759/2000000000) := imul_px (-293632257/1250000000) (-463821759/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-30972287/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-596968997/10000000000) := imul_px (-30972287/500000000) (-596968997/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-17966867681/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3500574789/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30825477313/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31241015841/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1814687/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818465/524288) := imul_nn (1814687/524288) (1818465/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (887/256) (1889/524288) (by norm_num) hx18
  have hc18 : (-4746761039/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9470570719/10000000000) := cos_encl2 _ (887/256) (isub (-4746761039/5000000000) (-9470570719/10000000000) (imul_py (-2370519293/2500000000) (-606849/640000) pt327.1 hd18.1 (by norm_num)) (imul_nx (-5722453/5000000000) (5722453/5000000000) pt327.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-3210673237/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1571162559/5000000000) := sin_encl2 _ (887/256) (iadd (-3210673237/10000000000) (-1571162559/5000000000) (imul_py (-3176509487/10000000000) (-794122217/2500000000) pt327.2 hd18.1 (by norm_num)) (imul_nx (-27331/8000000) (27331/8000000) pt327.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-447529179/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2207172283/10000000000) := imul_px (-447529179/2000000000) (-2207172283/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-756763373/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-5858699/80000000) := imul_px (-756763373/10000000000) (-5858699/80000000) hp18 hs18 (by norm_num)
  have hS18 : (-2525564197/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-4927511557/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1503435697/500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15254339233/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1848767/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1848767/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7229/2048) (1857/524288) (by norm_num) hx19
  have hc19 : (-9269354217/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4621241243/5000000000) := cos_encl2 _ (7229/2048) (isub (-9269354217/10000000000) (-4621241243/5000000000) (imul_py (-4627973691/5000000000) (-9255889321/10000000000) pt328.1 hd19.1 (by norm_num)) (imul_nx (-2681367/2000000000) (2681367/2000000000) pt328.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1908972157/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3752352429/10000000000) := sin_encl2 _ (7229/2048) (iadd (-1908972157/5000000000) (-3752352429/10000000000) (imul_py (-946290061/2500000000) (-3785136499/10000000000) pt328.2 hd19.1 (by norm_num)) (imul_nx (-3278407/1000000000) (3278407/1000000000) pt328.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2126537181/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1048060717/5000000000) := imul_px (-2126537181/10000000000) (-1048060717/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-875897107/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-212750913/2500000000) := imul_px (-875897107/10000000000) (-212750913/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-22331050757/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10903083831/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29192816833/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (14828837407/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (117563/32768) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (117797/32768) := imul_nn (117563/32768) (117797/32768) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7355/2048) (117/32768) (by norm_num) hx20
  have hc20 : (-9021227781/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8990127257/10000000000) := cos_encl2 _ (7355/2048) (isub (-9021227781/10000000000) (-8990127257/10000000000) (imul_py (-9005706223/10000000000) (-1801129763/2000000000) pt329.1 hd20.1 (by norm_num)) (imul_nx (-7760779/5000000000) (7760779/5000000000) pt329.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-4379252743/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4314914261/10000000000) := sin_encl2 _ (7355/2048) (iadd (-4379252743/10000000000) (-4314914261/10000000000) (imul_py (-2173548679/5000000000) (-2173534823/5000000000) pt329.2 hd20.1 (by norm_num)) (imul_nx (-6431077/2000000000) (6431077/2000000000) pt329.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-252151147/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-99343271/500000000) := imul_px (-252151147/1250000000) (-99343271/500000000) hp20 hc20 (by norm_num)
  have hi20 : (-244807831/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-14900293/156250000) := imul_px (-244807831/2500000000) (-14900293/156250000) hp20 hs20 (by norm_num)
  have hS20 : (-24348259933/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11896516541/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (28213585509/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14352028031/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3823413/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3830987/1048576) := imul_nn (3823413/1048576) (3830987/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7475/2048) (3787/1048576) (by norm_num) hx21
  have hc21 : (-8753261847/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4359024903/5000000000) := cos_encl2 _ (7475/2048) (isub (-8753261847/10000000000) (-4359024903/5000000000) (imul_py (-8735684313/10000000000) (-436781367/500000000) pt330.1 hd21.1 (by norm_num)) (imul_nx (-8788767/5000000000) (8788767/5000000000) pt330.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-979712581/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-604429023/1250000000) := sin_encl2 _ (7475/2048) (iadd (-979712581/2000000000) (-604429023/1250000000) (imul_py (-608376677/1250000000) (-4866981673/10000000000) pt330.2 hd21.1 (by norm_num)) (imul_nx (-31549489/10000000000) (31549489/10000000000) pt330.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-238764943/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-939971073/5000000000) := imul_px (-238764943/1250000000) (-939971073/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-53447737/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1042702549/10000000000) := imul_px (-53447737/500000000) (-1042702549/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-26258379477/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-6418243807/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27144630769/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (27661353513/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (485213/131072) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (486179/131072) := imul_nn (485213/131072) (486179/131072) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7589/2048) (483/131072) (by norm_num) hx22
  have hc22 : (-8471074357/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4215810377/5000000000) := cos_encl2 _ (7589/2048) (isub (-8471074357/10000000000) (-4215810377/5000000000) (imul_py (-8451376247/10000000000) (-528207429/625000000) pt331.1 hd22.1 (by norm_num)) (imul_nx (-1969811/1000000000) (1969811/1000000000) pt331.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1344157769/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5314308179/10000000000) := sin_encl2 _ (7589/2048) (iadd (-1344157769/2500000000) (-5314308179/10000000000) (imul_py (-213819511/400000000) (-133636287/250000000) pt331.2 hd22.1 (by norm_num)) (imul_nx (-31143301/10000000000) (31143301/10000000000) pt331.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1806040399/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1776051783/10000000000) := imul_px (-1806040399/10000000000) (-1776051783/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-143287801/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1119415447/10000000000) := imul_px (-143287801/1250000000) (-1119415447/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-7016104969/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-27449027011/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (25998328361/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (13270969033/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3937387/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945365/1048576) := imul_nn (3937387/1048576) (3945365/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3849/1024) (3989/1048576) (by norm_num) hx23
  have hc23 : (-8177059299/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-813296651/1000000000) := cos_encl2 _ (3849/1024) (isub (-8177059299/10000000000) (-813296651/1000000000) (imul_py (-815504241/1000000000) (-8154983399/10000000000) pt332.1 hd23.1 (by norm_num)) (imul_nx (-22016889/10000000000) (22016889/10000000000) pt332.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-2909267223/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1439111407/2500000000) := sin_encl2 _ (3849/1024) (iadd (-2909267223/5000000000) (-1439111407/2500000000) (imul_py (-5787510977/10000000000) (-5787469097/10000000000) pt332.2 hd23.1 (by norm_num)) (imul_nx (-31023469/10000000000) (31023469/10000000000) pt332.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-852518007/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1675195501/10000000000) := imul_px (-852518007/5000000000) (-1675195501/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-242649843/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-237137871/2000000000) := imul_px (-242649843/2000000000) (-237137871/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-2976945589/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-1820263907/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12392539573/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (25356248711/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1995553/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999583/524288) := imul_nn (1995553/524288) (1999583/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7803/2048) (2015/524288) (by norm_num) hx24
  have hc24 : (-7871553889/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-977981951/1250000000) := cos_encl2 _ (7803/2048) (isub (-7871553889/10000000000) (-977981951/1250000000) (imul_py (-7847733729/10000000000) (-980959471/1250000000) pt333.1 hd24.1 (by norm_num)) (imul_nx (-37219/15625000) (37219/15625000) pt333.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-6227989529/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1233524249/2000000000) := sin_encl2 _ (7803/2048) (iadd (-6227989529/10000000000) (-1233524249/2000000000) (imul_py (-247913131/400000000) (-6197782499/10000000000) pt333.2 hd24.1 (by norm_num)) (imul_nx (-15080627/5000000000) (15080627/5000000000) pt333.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1606775207/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-394333311/2500000000) := imul_px (-1606775207/10000000000) (-394333311/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (-317820957/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-310856773/2500000000) := imul_px (-317820957/2500000000) (-310856773/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (-31376231097/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-7675388939/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (11756897659/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24112821619/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (1010593/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1012575/262144) := imul_nn (1010593/262144) (1012575/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7903/2048) (991/262144) (by norm_num) hx25
  have hc25 : (-7560722417/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1502193653/2000000000) := cos_encl2 _ (7903/2048) (isub (-7560722417/10000000000) (-1502193653/2000000000) (imul_py (-3767936133/5000000000) (-470988651/625000000) pt334.1 hd25.1 (by norm_num)) (imul_nx (-24850151/10000000000) (24850151/10000000000) pt334.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-330098379/500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6544943911/10000000000) := sin_encl2 _ (7903/2048) (iadd (-330098379/500000000) (-6544943911/10000000000) (imul_py (-102710613/156250000) (-6573432259/10000000000) pt334.2 hd25.1 (by norm_num)) (imul_nx (-7122087/2500000000) (7122087/2500000000) pt334.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-756072873/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-370855607/2500000000) := imul_px (-756072873/5000000000) (-370855607/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (-660197309/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1292631821/10000000000) := imul_px (-660197309/5000000000) (-1292631821/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-32888376843/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-4023122273/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (221934007/100000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (11410094899/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4091341/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099635/1048576) := imul_nn (4091341/1048576) (4099635/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7999/2048) (4147/1048576) (by norm_num) hx26
  have hc26 : (-3623470479/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7192153809/10000000000) := cos_encl2 _ (7999/2048) (isub (-3623470479/5000000000) (-7192153809/10000000000) (imul_py (-1443915123/2000000000) (-451219947/625000000) pt335.1 hd26.1 (by norm_num)) (imul_nx (-27365343/10000000000) (27365343/10000000000) pt335.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1736981497/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1378153331/2000000000) := sin_encl2 _ (7999/2048) (iadd (-1736981497/2500000000) (-1378153331/2000000000) (imul_py (-6919373379/10000000000) (-216228727/312500000) pt335.2 hd26.1 (by norm_num)) (imul_nx (-28552609/10000000000) (28552609/10000000000) pt335.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-71062151/500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-139265861/1000000000) := imul_px (-71062151/500000000) (-139265861/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-34065033/250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-66714963/500000000) := imul_px (-34065033/250000000) (-66714963/500000000) hp26 hs26 (by norm_num)
  have hS26 : (-34309619863/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-16788818397/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1041539969/500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (10742945269/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (2069511/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (2073593/524288) := imul_nn (2069511/524288) (2073593/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2023/512) (2041/524288) (by norm_num) hx27
  have hc27 : (-3463107917/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3434897313/5000000000) := cos_encl2 _ (2023/512) (isub (-3463107917/5000000000) (-3434897313/5000000000) (imul_py (-1379606273/2000000000) (-1379595819/2000000000) pt336.1 hd27.1 (by norm_num)) (imul_nx (-28184469/10000000000) (28184469/10000000000) pt336.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3633411589/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7213061643/10000000000) := sin_encl2 _ (2023/512) (iadd (-3633411589/5000000000) (-7213061643/10000000000) (imul_py (-7239969841/10000000000) (-361995749/500000000) pt336.2 hd27.1 (by norm_num)) (imul_nx (-26853337/10000000000) (26853337/10000000000) pt336.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1332951799/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1305179477/10000000000) := imul_px (-1332951799/10000000000) (-1305179477/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1398501759/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-685198069/5000000000) := imul_px (-1398501759/10000000000) (-685198069/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17821285831/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-34882816271/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (19432297621/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1571523/781250) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (1046115/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1048221/262144) := imul_nn (1046115/262144) (1048221/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8181/2048) (1053/262144) (by norm_num) hx28
  have hc28 : (-330362433/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3273339441/5000000000) := cos_encl2 _ (8181/2048) (isub (-330362433/500000000) (-3273339441/5000000000) (imul_py (-3288495151/5000000000) (-164423431/250000000) pt337.1 hd28.1 (by norm_num)) (imul_nx (-15129179/5000000000) (15129179/5000000000) pt337.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7559227103/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7506328417/10000000000) := sin_encl2 _ (8181/2048) (iadd (-7559227103/10000000000) (-7506328417/10000000000) (imul_py (-7532808147/10000000000) (-7532747373/10000000000) pt337.2 hd28.1 (by norm_num)) (imul_nx (-6604739/2500000000) (6604739/2500000000) pt337.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-249730699/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1221205431/10000000000) := imul_px (-249730699/2000000000) (-1221205431/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-285712127/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-140021669/1000000000) := imul_px (-285712127/2000000000) (-140021669/1000000000) hp28 hs28 (by norm_num)
  have hS28 : (-36891225157/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-18052010851/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (9001868493/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1871527771/1000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4228369/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4237039/1048576) := imul_nn (4228369/1048576) (4237039/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8267/2048) (4335/1048576) (by norm_num) hx29
  have hc29 : (-3143611119/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1244531369/2000000000) := cos_encl2 _ (8267/2048) (isub (-3143611119/5000000000) (-1244531369/2000000000) (imul_py (-6254966269/10000000000) (-3127456407/5000000000) pt338.1 hd29.1 (by norm_num)) (imul_nx (-32255969/10000000000) (32255969/10000000000) pt338.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7828127853/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3888171443/5000000000) := sin_encl2 _ (8267/2048) (iadd (-7828127853/10000000000) (-3888171443/5000000000) (imul_py (-1950567177/2500000000) (-7802202031/10000000000) pt338.2 hd29.1 (by norm_num)) (imul_nx (-5171829/2000000000) (5171829/2000000000) pt338.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-233501737/2000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-57020901/500000000) := imul_px (-233501737/2000000000) (-57020901/500000000) hp29 hc29 (by norm_num)
  have hi29 : (-1453647877/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1425159989/10000000000) := imul_px (-1453647877/10000000000) (-1425159989/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-19029366921/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-18622219861/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (16550089109/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (17290117721/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4271337/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4280087/1048576) := imul_nn (4271337/1048576) (4280087/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8351/2048) (4375/1048576) (by norm_num) hx30
  have hc30 : (-5963376831/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-737016567/1250000000) := cos_encl2 _ (8351/2048) (isub (-5963376831/10000000000) (-737016567/1250000000) (imul_py (-5929780491/10000000000) (-1482432219/2500000000) pt339.1 hd30.1 (by norm_num)) (imul_nx (-1679817/500000000) (1679817/500000000) pt339.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-8076927219/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-501710949/625000000) := sin_encl2 _ (8351/2048) (iadd (-8076927219/10000000000) (-501710949/625000000) (imul_py (-4026093123/5000000000) (-8052116157/10000000000) pt339.2 hd30.1 (by norm_num)) (imul_nx (-24740973/10000000000) (24740973/10000000000) pt339.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-54437977/500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1062273161/10000000000) := imul_px (-54437977/500000000) (-1062273161/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-147463959/1000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1446247207/10000000000) := imul_px (-147463959/1000000000) (-1446247207/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-19573746691/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-38306712883/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (15075449519/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (7921935257/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (1078097/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1080239/262144) := imul_nn (1078097/262144) (1080239/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8431/2048) (1071/262144) (by norm_num) hx31
  have hc31 : (-1411154251/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1394233273/2500000000) := cos_encl2 _ (8431/2048) (isub (-1411154251/2500000000) (-1394233273/2500000000) (imul_py (-2805399231/5000000000) (-2805375817/5000000000) pt340.1 hd31.1 (by norm_num)) (imul_nx (-16909271/5000000000) (16909271/5000000000) pt340.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8300539991/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4127312307/5000000000) := sin_encl2 _ (8431/2048) (iadd (-8300539991/10000000000) (-4127312307/5000000000) (imul_py (-1655523369/2000000000) (-103469347/125000000) pt340.2 hd31.1 (by norm_num)) (imul_nx (-11461573/5000000000) (11461573/5000000000) pt340.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1013803833/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-494149733/5000000000) := imul_px (-1013803833/10000000000) (-494149733/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-186352751/1250000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-182852317/1250000000) := imul_px (-186352751/1250000000) (-182852317/1250000000) hp31 hs31 (by norm_num)
  have hS31 : (-8032259443/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-39295012349/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (13584627511/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (7190525989/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4352311/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4360905/1048576) := imul_nn (4352311/1048576) (4360905/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8509/2048) (4297/1048576) (by norm_num) hx32
  have hc32 : (-5326317081/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5256728541/10000000000) := cos_encl2 _ (8509/2048) (isub (-5326317081/10000000000) (-5256728541/10000000000) (imul_py (-5291545027/10000000000) (-1058300119/2000000000) pt341.1 hd32.1 (by norm_num)) (imul_nx (-17386027/5000000000) (17386027/5000000000) pt341.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-4253469679/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1057937407/1250000000) := sin_encl2 _ (8509/2048) (iadd (-4253469679/5000000000) (-1057937407/1250000000) (imul_py (-8485254931/10000000000) (-8485183683/10000000000) pt341.2 hd32.1 (by norm_num)) (imul_nx (-21684427/10000000000) (21684427/10000000000) pt341.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-94156943/1000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-91677049/1000000000) := imul_px (-94156943/1000000000) (-91677049/1000000000) hp32 hc32 (by norm_num)
  have hi32 : (-751914871/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-369007373/2500000000) := imul_px (-751914871/5000000000) (-369007373/2500000000) hp32 hs32 (by norm_num)
  have hS32 : (-8220573329/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40211782839/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (12080797769/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (6452511243/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4391031/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4400009/1048576) := imul_nn (4391031/1048576) (4400009/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8585/2048) (4489/1048576) (by norm_num) hx33
  have hc33 : (-1002046579/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1233976231/2500000000) := cos_encl2 _ (8585/2048) (isub (-1002046579/2000000000) (-1233976231/2500000000) (imul_py (-310818231/625000000) (-4973046123/10000000000) pt342.1 hd33.1 (by norm_num)) (imul_nx (-37141199/10000000000) (37141199/10000000000) pt342.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4348511971/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8654364389/10000000000) := sin_encl2 _ (8585/2048) (iadd (-4348511971/5000000000) (-8654364389/10000000000) (imul_py (-8675733917/10000000000) (-4337827207/5000000000) pt342.2 hd33.1 (by norm_num)) (imul_nx (-851601/400000000) (851601/400000000) pt342.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-174434073/2000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-847574313/10000000000) := imul_px (-174434073/2000000000) (-847574313/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-189244859/1250000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1486093649/10000000000) := imul_px (-189244859/1250000000) (-1486093649/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-4197503701/1000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-1283104911/312500000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (10566838897/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (11418928837/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2214261/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2218635/524288) := imul_nn (2214261/524288) (2218635/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4329/1024) (2187/524288) (by norm_num) hx34
  have hc34 : (-4697661801/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-577976157/1250000000) := cos_encl2 _ (4329/1024) (isub (-4697661801/10000000000) (-577976157/1250000000) (imul_py (-1165188951/2500000000) (-4660715253/10000000000) pt343.1 hd34.1 (by norm_num)) (imul_nx (-36905997/10000000000) (36905997/10000000000) pt343.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8866890831/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8827930367/10000000000) := sin_encl2 _ (4329/1024) (iadd (-8866890831/10000000000) (-8827930367/10000000000) (imul_py (-8847449087/10000000000) (-8847372111/10000000000) pt343.2 hd34.1 (by norm_num)) (imul_nx (-1215109/625000000) (1215109/625000000) pt343.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-805642967/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-97765973/1250000000) := imul_px (-805642967/10000000000) (-97765973/1250000000) hp34 hc34 (by norm_num)
  have hi34 : (-190082549/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1493264371/10000000000) := imul_px (-190082549/1250000000) (-1493264371/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42780679977/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-5230185617/1250000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (1809235701/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (4962832233/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (69763/16384) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (69901/16384) := imul_nn (69763/16384) (69901/16384) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8729/2048) (69/16384) (by norm_num) hx35
  have hc35 : (-4389211953/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1078334177/2500000000) := cos_encl2 _ (8729/2048) (isub (-4389211953/10000000000) (-1078334177/2500000000) (imul_py (-34810349/80000000) (-1087813759/2500000000) pt344.1 hd35.1 (by norm_num)) (imul_nx (-4739791/1250000000) (4739791/1250000000) pt344.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-902200461/1000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8985274461/10000000000) := sin_encl2 _ (8729/2048) (iadd (-902200461/1000000000) (-8985274461/10000000000) (imul_py (-9003679459/10000000000) (-2250899903/2500000000) pt344.2 hd35.1 (by norm_num)) (imul_nx (-18325151/10000000000) (18325151/10000000000) pt344.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-741912991/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-359515341/5000000000) := imul_px (-741912991/10000000000) (-359515341/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-762499339/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-748919973/5000000000) := imul_px (-762499339/5000000000) (-748919973/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-5440324121/1250000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-21280257809/5000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (7521179827/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (210695613/250000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp346 rp347 h1 h2
  have hx36 : (4500041/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4509111/1048576) := imul_nn (4500041/1048576) (4509111/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4399/1024) (4535/1048576) (by norm_num) hx36
  have hc36 : (-1021271743/2500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-801189047/2000000000) := cos_encl2 _ (4399/1024) (isub (-1021271743/2500000000) (-801189047/2000000000) (imul_py (-2022767511/5000000000) (-809099437/2000000000) pt345.1 hd36.1 (by norm_num)) (imul_nx (-791039/200000000) (791039/200000000) pt345.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9162639911/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2281890301/2500000000) := sin_encl2 _ (4399/1024) (iadd (-9162639911/10000000000) (-2281890301/2500000000) (imul_py (-9145143323/10000000000) (-17861441/19531250) pt345.2 hd36.1 (by norm_num)) (imul_nx (-4374147/2500000000) (4374147/2500000000) pt345.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-680848397/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-164594009/2500000000) := imul_px (-680848397/10000000000) (-164594009/2500000000) hp36 hc36 (by norm_num)
  have hi36 : (-1527107927/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1500112263/10000000000) := imul_px (-1527107927/10000000000) (-1500112263/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-8840688273/2000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-21609445827/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (59940719/100000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (6927712257/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have e1 := imul_nx (21440622031/10000000000) (22101720683/10000000000) hM hS36 (by norm_num)
  have e2 := imul_nn (7178837673/10000000000) (8313254709/10000000000) hT hI36 (by norm_num)
  have e3 := icmul (-6127635573/2500000000) (-1481346081/625000000) (((36:ℕ)):ℝ) (by positivity) hr36 (by norm_num)
  have hPR : (1027229353/2500000000) ≤ PRe 36 σ t ∧ PRe 36 σ t ≤ (419589881/625000000) := iadd (1027229353/2500000000) (419589881/625000000) (iadd (3577432463/1250000000) (950467981/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-26522064819/5000000000) (-51761375707/10000000000) hT hS36 (by norm_num)
  have f2 := imul_py (-3463856129/10000000000) (-1486810803/5000000000) hM hI36 (by norm_num)
  have f3 := icmul (-13743971343/2500000000) (-13501010367/2500000000) (((36:ℕ)):ℝ) (by positivity) hi36 (by norm_num)
  have hPI : (983383359/2500000000) ≤ PIm 36 σ t ∧ PIm 36 σ t ≤ (3339182897/5000000000) := isub (983383359/2500000000) (3339182897/5000000000) (isub (-97793961/19531250) (-24148759789/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1027229353/2500000000)^2 ≤ PRe 36 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (983383359/2500000000)^2 ≤ PIm 36 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 36 σ t (1/2) (129/256) (6/5) (2796205/16777216) (1027229353/2500000000) (983383359/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp36.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨48, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp137 rp138 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt348.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt348.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt348.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt348.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4737091399/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4767622563/10000000000) := imul_nn (4737091399/10000000000) (4767622563/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5182083997/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2606154663/5000000000) := imul_nn (5182083997/10000000000) (2606154663/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14737091399/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14767622563/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5182083997/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2606154663/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp140 rp141 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt349.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt349.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt349.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt349.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (714036953/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (146463189/1000000000) := imul_nn (714036953/5000000000) (146463189/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (5535269857/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (556702173/1000000000) := imul_nn (5535269857/10000000000) (556702173/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (3233033061/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16232254453/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5358676927/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (673708191/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp143 rp144 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt350.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt350.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt350.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt350.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-92124279/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-84932223/2000000000) := imul_px (-92124279/2000000000) (-84932223/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4924876201/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2477332047/5000000000) := imul_nn (4924876201/10000000000) (2477332047/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1570454391/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7903796669/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3128446011/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (314679903/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp146 rp147 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt351.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt351.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt351.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt351.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1569266887/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-763348551/5000000000) := imul_px (-1569266887/10000000000) (-763348551/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1032942503/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4170142043/10000000000) := imul_nn (1032942503/2500000000) (4170142043/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14135277023/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3570224059/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19774000067/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19904137193/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt352.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt352.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt352.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt352.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2219963903/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1087758651/5000000000) := imul_px (-2219963903/10000000000) (-1087758651/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3368513333/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3411101607/10000000000) := imul_nn (3368513333/10000000000) (3411101607/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (74470707/62500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6052689467/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (115712567/50000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (58288097/25000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp152 rp153 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt353.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt353.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt353.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt353.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-129801727/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-510308121/2000000000) := imul_px (-129801727/500000000) (-510308121/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2687065433/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (341418191/1250000000) := imul_nn (2687065433/10000000000) (341418191/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (465963929/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9553838329/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25829578833/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3255823041/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp155 rp156 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt354.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt354.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt354.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt354.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2799761289/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-43055949/156250000) := imul_px (-2799761289/10000000000) (-43055949/156250000) hp8 hc8 (by norm_num)
  have hi8 : (2094812879/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1070174741/5000000000) := imul_nn (2094812879/10000000000) (1070174741/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (6519517291/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6798257593/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (872637241/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2818693381/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp158 rp159 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt355.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt355.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt355.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt355.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1446241443/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2850685583/10000000000) := imul_px (-1446241443/5000000000) (-2850685583/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (317004333/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1629407329/10000000000) := imul_nn (317004333/2000000000) (1629407329/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (725406881/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (394757201/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29509413377/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29816341139/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp161 rp162 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt356.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt356.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt356.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt356.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2912445809/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-574703493/2000000000) := imul_px (-2912445809/10000000000) (-574703493/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (286766407/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1189441127/10000000000) := imul_nn (286766407/2500000000) (1189441127/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (178647149/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (214810909/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6131295801/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15502891133/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp164 rp165 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt357.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt357.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt357.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt357.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2883810901/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-711918873/2500000000) := imul_px (-2883810901/10000000000) (-711918873/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (96409499/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (812157227/10000000000) := imul_nn (96409499/1250000000) (812157227/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-433844461/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1773620947/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31427754997/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31817939493/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp167 rp168 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt358.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt358.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt358.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt358.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-564508801/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2789784871/10000000000) := imul_px (-564508801/2000000000) (-2789784871/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (450185689/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (487489941/10000000000) := imul_nn (450185689/10000000000) (487489941/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-499176631/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2281702909/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15938970343/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16152714717/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp170 rp171 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt359.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt359.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt359.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt359.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1370171869/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2710632823/10000000000) := imul_px (-1370171869/5000000000) (-2710632823/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (540379/31250000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (104213667/5000000000) := imul_nn (540379/31250000) (104213667/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-241628439/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-7274038641/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16025430983/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (127007253/39062500) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp173 rp174 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt360.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt360.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt360.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt360.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-264503769/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2617235729/10000000000) := imul_px (-264503769/1000000000) (-2617235729/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-66855491/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-268653/80000000) := imul_px (-66855491/10000000000) (-268653/80000000) hp14 hs14 (by norm_num)
  have hS14 : (-5188573869/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-989127437/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1279360259/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32480275143/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp176 rp177 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt361.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt361.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt361.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt361.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-635834219/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1256593907/5000000000) := imul_px (-635834219/2500000000) (-1256593907/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-275562519/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-5999533/250000000) := imul_px (-275562519/10000000000) (-5999533/250000000) hp15 hs15 (by norm_num)
  have hS15 : (-6460242307/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1550557773/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (7927110989/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32240293823/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp179 rp180 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt362.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt362.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt362.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt362.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1218207753/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-240427769/1000000000) := imul_px (-1218207753/5000000000) (-240427769/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (-228554203/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-419960343/10000000000) := imul_px (-228554203/5000000000) (-419960343/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-383922503/250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-7404369937/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (625026711/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (795508337/250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp182 rp183 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt363.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt363.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt363.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt363.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-465454161/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1146792121/5000000000) := imul_px (-465454161/2000000000) (-1146792121/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-19144951/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-17958703/312500000) := imul_px (-19144951/312500000) (-17958703/312500000) hp17 hs17 (by norm_num)
  have hS17 : (-707366837/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-4275581029/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15319348559/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3905706873/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp185 rp186 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt364.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt364.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt364.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt364.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2217165503/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2182033571/10000000000) := imul_px (-2217165503/10000000000) (-2182033571/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-749349851/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-177555651/2500000000) := imul_px (-749349851/10000000000) (-177555651/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-4975334107/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-19284357687/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29889347267/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1526771619/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp188 rp189 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt365.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt365.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt365.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt365.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-527006133/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2072150303/10000000000) := imul_px (-527006133/2500000000) (-2072150303/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-216473961/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-165409161/2000000000) := imul_px (-216473961/2500000000) (-165409161/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-68779253/31250000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2135650799/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29023451423/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1188335463/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp191 rp192 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt366.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt366.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt366.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt366.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1000156733/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-490921601/2500000000) := imul_px (-1000156733/5000000000) (-490921601/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-241997389/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-928899971/10000000000) := imul_px (-241997389/2500000000) (-928899971/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-12004837213/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11660097197/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (28055461867/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7194871651/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (3815931/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3831301/1048576) := imul_nn (3815931/1048576) (3831301/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1867/512) (7685/1048576) (by norm_num) hx21
  have hc21 : (-8787719793/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2179145563/2500000000) := cos_encl2 _ (1867/512) (isub (-8787719793/10000000000) (-2179145563/2500000000) (imul_py (-8752268553/10000000000) (-2188008373/2500000000) pt367.1 hd21.1 (by norm_num)) (imul_nx (-886281/250000000) (886281/250000000) pt367.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4901272013/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4772851573/10000000000) := sin_encl2 _ (1867/512) (iadd (-4901272013/10000000000) (-4772851573/10000000000) (imul_py (-4837126749/10000000000) (-4836996837/10000000000) pt367.2 hd21.1 (by norm_num)) (imul_nx (-4009079/625000000) (4009079/625000000) pt367.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1894968257/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-371480813/2000000000) := imul_px (-1894968257/10000000000) (-371480813/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-42276063/400000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-508520063/5000000000) := imul_px (-42276063/400000000) (-508520063/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-25904642683/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-25177598459/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6749640073/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (13881223239/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp197 rp198 h1 h2
  have hx22 : (1937119/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1944865/524288) := imul_nn (1937119/524288) (1944865/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3791/1024) (3873/524288) (by norm_num) hx22
  have hc22 : (-2127217979/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430092099/10000000000) := cos_encl2 _ (3791/1024) (isub (-2127217979/2500000000) (-8430092099/10000000000) (imul_py (-1693919511/2000000000) (-423468323/500000000) pt368.1 hd22.1 (by norm_num)) (imul_nx (-39274361/10000000000) (39274361/10000000000) pt368.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-107582727/200000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5253858719/10000000000) := sin_encl2 _ (3791/1024) (iadd (-107582727/200000000) (-5253858719/10000000000) (imul_py (-5316570067/10000000000) (-2658212501/5000000000) pt368.2 hd22.1 (by norm_num)) (imul_nx (-62566283/10000000000) (62566283/10000000000) pt368.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-448081661/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-175441791/1000000000) := imul_px (-448081661/2500000000) (-175441791/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-566536287/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-546700067/5000000000) := imul_px (-566536287/5000000000) (-546700067/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-27696969327/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-26932016369/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (12932743859/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (3333630793/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp200 rp201 h1 h2
  have hx23 : (3929953/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945631/1048576) := imul_nn (3929953/1048576) (3945631/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7691/2048) (7839/1048576) (by norm_num) hx23
  have hc23 : (-8217834217/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4065744939/5000000000) := cos_encl2 _ (7691/2048) (isub (-8217834217/10000000000) (-4065744939/5000000000) (imul_py (-8174776267/10000000000) (-2043636957/2500000000) pt369.1 hd23.1 (by norm_num)) (imul_nx (-861159/200000000) (861159/200000000) pt369.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5820716971/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-569832917/1000000000) := sin_encl2 _ (7691/2048) (iadd (-5820716971/10000000000) (-569832917/1000000000) (imul_py (-1151920709/2000000000) (-1439860649/2500000000) pt369.2 hd23.1 (by norm_num)) (imul_nx (-30556713/5000000000) (30556713/5000000000) pt369.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1692678657/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-330900509/2000000000) := imul_px (-1692678657/10000000000) (-330900509/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-599464721/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1159430837/10000000000) := imul_px (-599464721/5000000000) (-1159430837/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1836852999/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-14293259457/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6166639569/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (25509615507/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp203 rp204 h1 h2
  have hx24 : (1991581/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999459/524288) := imul_nn (1991581/524288) (1999459/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7795/2048) (3939/524288) (by norm_num) hx24
  have hc24 : (-7918217963/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-782532799/1000000000) := cos_encl2 _ (7795/2048) (isub (-7918217963/10000000000) (-782532799/1000000000) (imul_py (-7871884061/10000000000) (-1967915473/2500000000) pt370.1 hd24.1 (by norm_num)) (imul_nx (-23166951/5000000000) (23166951/5000000000) pt370.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-778283461/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1526952493/2500000000) := sin_encl2 _ (7795/2048) (iadd (-778283461/1250000000) (-1526952493/2500000000) (imul_py (-3083562929/5000000000) (-3083475901/5000000000) pt370.2 hd24.1 (by norm_num)) (imul_nx (-5914183/1000000000) (5914183/1000000000) pt370.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-798179793/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-389541533/2500000000) := imul_px (-798179793/5000000000) (-389541533/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (-1255252401/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1216176837/10000000000) := imul_px (-1255252401/10000000000) (-1216176837/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-3098600757/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-15072342523/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (187290447/80000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (2429343867/1000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp206 rp207 h1 h2
  have hx25 : (1008549/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1012571/262144) := imul_nn (1008549/262144) (1012571/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7895/2048) (2011/262144) (by norm_num) hx25
  have hc25 : (-1522338731/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-938883571/1250000000) := cos_encl2 _ (7895/2048) (isub (-1522338731/2000000000) (-938883571/1250000000) (imul_py (-189037309/250000000) (-7561269863/10000000000) pt371.1 hd25.1 (by norm_num)) (imul_nx (-10040259/2000000000) (10040259/2000000000) pt371.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-412624941/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3242896347/5000000000) := sin_encl2 _ (7895/2048) (iadd (-412624941/625000000) (-3242896347/5000000000) (imul_py (-3271996077/5000000000) (-1635949899/2500000000) pt371.2 hd25.1 (by norm_num)) (imul_nx (-29003451/5000000000) (29003451/5000000000) pt371.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-300663609/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1464906787/10000000000) := imul_px (-300663609/2000000000) (-1464906787/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-325975557/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-632472041/5000000000) := imul_px (-325975557/2500000000) (-632472041/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-6497865123/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-31609591833/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (22107403647/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (5757123647/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp209 rp210 h1 h2
  have hx26 : (4083149/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099635/1048576) := imul_nn (4083149/1048576) (4099635/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7991/2048) (8243/1048576) (by norm_num) hx26
  have hc26 : (-7300721303/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3596076661/5000000000) := cos_encl2 _ (7991/2048) (isub (-7300721303/10000000000) (-3596076661/5000000000) (imul_py (-1811637317/2500000000) (-7246325357/10000000000) pt372.1 hd26.1 (by norm_num)) (imul_nx (-10834407/2000000000) (10834407/2000000000) pt372.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6948085313/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1366788029/2000000000) := sin_encl2 _ (7991/2048) (iadd (-6948085313/10000000000) (-1366788029/2000000000) (imul_py (-6891119193/10000000000) (-1378181253/2000000000) pt372.2 hd26.1 (by norm_num)) (imul_nx (-1424153/250000000) (1424153/250000000) pt372.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-706841671/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1375046819/10000000000) := imul_px (-706841671/5000000000) (-1375046819/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-672700139/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-653280543/5000000000) := imul_px (-672700139/5000000000) (-653280543/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-33903008957/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-8246159663/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (20762003369/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (10860966751/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp212 rp213 h1 h2
  have hx27 : (4130893/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4147123/1048576) := imul_nn (4130893/1048576) (4147123/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2021/512) (8115/1048576) (by norm_num) hx27
  have hc27 : (-139641629/200000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-274809229/400000000) := cos_encl2 _ (2021/512) (isub (-139641629/200000000) (-274809229/400000000) (imul_py (-6926259797/10000000000) (-3463026189/5000000000) pt373.1 hd27.1 (by norm_num)) (imul_nx (-55821653/10000000000) (55821653/10000000000) pt373.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1816643007/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7159150443/10000000000) := sin_encl2 _ (2021/512) (iadd (-1816643007/2500000000) (-7159150443/10000000000) (imul_py (-3606484619/5000000000) (-7212753233/10000000000) pt373.2 hd27.1 (by norm_num)) (imul_nx (-5360279/1000000000) (5360279/1000000000) pt373.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1326514723/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1288565883/10000000000) := imul_px (-1326514723/10000000000) (-1288565883/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1380564643/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1342755051/10000000000) := imul_px (-1380564643/10000000000) (-1342755051/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-220184523/62500000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-6854640907/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (9690719363/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (20379178451/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp215 rp216 h1 h2
  have hx28 : (1044067/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1048221/262144) := imul_nn (1044067/262144) (1048221/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8173/2048) (2077/262144) (by norm_num) hx28
  have hc28 : (-6665844459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6546678339/10000000000) := cos_encl2 _ (8173/2048) (isub (-6665844459/10000000000) (-6546678339/10000000000) (imul_py (-165159127/250000000) (-3303078859/5000000000) pt374.1 hd28.1 (by norm_num)) (imul_nx (-59479379/10000000000) (59479379/10000000000) pt374.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7559402439/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1863620169/2500000000) := sin_encl2 _ (8173/2048) (iadd (-7559402439/10000000000) (-1863620169/2500000000) (imul_py (-3753529687/5000000000) (-7506823741/10000000000) pt374.2 hd28.1 (by norm_num)) (imul_nx (-10468613/2000000000) (10468613/2000000000) pt374.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-621718173/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-301353163/2500000000) := imul_px (-621718173/5000000000) (-301353163/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (-705059637/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1372562521/10000000000) := imul_px (-705059637/5000000000) (-1372562521/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-18236480013/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-35478617187/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4492829863/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1900661593/1000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp218 rp219 h1 h2
  have hx29 : (4220177/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4237039/1048576) := imul_nn (4220177/1048576) (4237039/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8259/2048) (8431/1048576) (by norm_num) hx29
  have hc29 : (-634793273/1000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3111328131/5000000000) := cos_encl2 _ (8259/2048) (isub (-634793273/1000000000) (-3111328131/5000000000) (imul_py (-3142698041/5000000000) (-628519291/1000000000) pt375.1 hd29.1 (by norm_num)) (imul_nx (-7817081/1250000000) (7817081/1250000000) pt375.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7828313057/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7726987093/10000000000) := sin_encl2 _ (8259/2048) (iadd (-7828313057/10000000000) (-7726987093/10000000000) (imul_py (-7777775781/10000000000) (-7777524369/10000000000) pt375.2 hd29.1 (by norm_num)) (imul_nx (-12634319/2500000000) (12634319/2500000000) pt375.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1163379057/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-562757777/5000000000) := imul_px (-1163379057/10000000000) (-562757777/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1434686827/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-349402401/2500000000) := imul_px (-1434686827/10000000000) (-349402401/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-37636339083/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36604132741/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (132293061/80000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (8804503163/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp221 rp222 h1 h2
  have hx30 : (4262511/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4279697/1048576) := imul_nn (4262511/1048576) (4279697/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4171/1024) (8593/1048576) (by norm_num) hx30
  have hc30 : (-188465049/312500000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2949567769/5000000000) := cos_encl2 _ (4171/1024) (isub (-188465049/312500000) (-2949567769/5000000000) (imul_py (-5965108703/10000000000) (-5964908403/10000000000) pt376.1 hd30.1 (by norm_num)) (imul_nx (-13154573/2000000000) (13154573/2000000000) pt376.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-4037466791/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7976896861/10000000000) := sin_encl2 _ (4171/1024) (iadd (-4037466791/5000000000) (-7976896861/10000000000) (imul_py (-8026049973/10000000000) (-802578047/1000000000) pt376.2 hd30.1 (by norm_num)) (imul_nx (-48883609/10000000000) (48883609/10000000000) pt376.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1086551937/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1048787183/10000000000) := imul_px (-1086551937/10000000000) (-1048787183/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-290963589/2000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1418185281/10000000000) := imul_px (-290963589/2000000000) (-1418185281/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-1936144551/500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-9413229981/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (377045367/250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3238164209/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp224 rp225 h1 h2
  have hx31 : (4304077/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4321075/1048576) := imul_nn (4304077/1048576) (4321075/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8423/2048) (8499/1048576) (by norm_num) hx31
  have hc31 : (-1427501061/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-278799521/500000000) := cos_encl2 _ (8423/2048) (isub (-1427501061/2500000000) (-278799521/500000000) (imul_py (-2821545007/5000000000) (-112858093/200000000) pt377.1 hd31.1 (by norm_num)) (imul_nx (-6691423/1000000000) (6691423/1000000000) pt377.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-415068769/500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8209626571/10000000000) := sin_encl2 _ (8423/2048) (iadd (-415068769/500000000) (-8209626571/10000000000) (imul_py (-4127818283/5000000000) (-1651073077/2000000000) pt377.2 hd31.1 (by norm_num)) (imul_nx (-22869407/5000000000) (22869407/5000000000) pt377.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-505941487/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-974966173/10000000000) := imul_px (-505941487/5000000000) (-974966173/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1471105807/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-71772973/500000000) := imul_px (-1471105807/10000000000) (-71772973/500000000) hp31 hs31 (by norm_num)
  have hS31 : (-19867386997/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38627886097/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (13610708873/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2951072317/2000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp227 rp228 h1 h2
  have hx32 : (2171935/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2180577/524288) := imul_nn (2171935/524288) (2180577/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8501/2048) (4321/524288) (by norm_num) hx32
  have hc32 : (-5394411741/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5254707617/10000000000) := cos_encl2 _ (8501/2048) (isub (-5394411741/10000000000) (-5254707617/10000000000) (imul_py (-5324650099/10000000000) (-5324469259/10000000000) pt378.1 hd32.1 (by norm_num)) (imul_nx (-34880821/5000000000) (34880821/5000000000) pt378.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8508404069/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6736279/8000000) := sin_encl2 _ (8501/2048) (iadd (-8508404069/10000000000) (-6736279/8000000) (imul_py (-2116130037/2500000000) (-8464232671/10000000000) pt378.2 hd32.1 (by norm_num)) (imul_nx (-43883921/10000000000) (43883921/10000000000) pt378.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-940783971/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-180819061/2000000000) := imul_px (-940783971/10000000000) (-180819061/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1483863403/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-724378817/5000000000) := imul_px (-1483863403/10000000000) (-724378817/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-8135111593/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-19765990701/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (1212684547/1000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (13306603951/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp230 rp231 h1 h2
  have hx33 : (4382199/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4399625/1048576) := imul_nn (4382199/1048576) (4399625/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (67/16) (8713/1048576) (by norm_num) hx33
  have hc33 : (-63538461/125000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4939088793/10000000000) := cos_encl2 _ (67/16) (isub (-63538461/125000000) (-4939088793/10000000000) (imul_py (-5011169337/10000000000) (-313187271/625000000) pt379.1 hd33.1 (by norm_num)) (imul_nx (-71907543/10000000000) (71907543/10000000000) pt379.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-108692943/125000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4305928711/5000000000) := sin_encl2 _ (67/16) (iadd (-108692943/125000000) (-4305928711/5000000000) (imul_py (-270431119/312500000) (-4326748527/5000000000) pt379.2 hd33.1 (by norm_num)) (imul_nx (-2602477/625000000) (2602477/625000000) pt379.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-872847623/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-836615877/10000000000) := imul_px (-872847623/10000000000) (-836615877/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1493148801/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1458733979/10000000000) := imul_px (-1493148801/10000000000) (-1458733979/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-10387101397/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-40368597279/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (10633696669/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (2961967493/2500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp233 rp234 h1 h2
  have hx34 : (4419387/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4437189/1048576) := imul_nn (4419387/1048576) (4437189/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8649/2048) (8901/1048576) (by norm_num) hx34
  have hc34 : (-2387259711/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4624493389/10000000000) := cos_encl2 _ (8649/2048) (isub (-2387259711/5000000000) (-4624493389/10000000000) (imul_py (-2349795533/5000000000) (-939884349/2000000000) pt380.1 hd34.1 (by norm_num)) (imul_nx (-18732089/2500000000) (18732089/2500000000) pt380.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4433387547/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-137291729/156250000) := sin_encl2 _ (8649/2048) (iadd (-4433387547/5000000000) (-137291729/156250000) (imul_py (-4413440943/5000000000) (-1103320483/1250000000) pt380.2 hd34.1 (by norm_num)) (imul_nx (-4986651/1250000000) (4986651/1250000000) pt380.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-807622173/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-77154201/1000000000) := imul_px (-807622173/10000000000) (-77154201/1000000000) hp34 hc34 (by norm_num)
  have hi34 : (-187479711/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-366488011/2500000000) := imul_px (-187479711/1250000000) (-366488011/2500000000) hp34 hs34 (by norm_num)
  have hS34 : (-42356027761/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41140139289/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (9133858981/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (1297739741/1250000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp236 rp237 h1 h2
  have hx35 : (4456187/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4474117/1048576) := imul_nn (4456187/1048576) (4474117/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8721/2048) (8965/1048576) (by norm_num) hx35
  have hc35 : (-1115815931/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4309437879/10000000000) := cos_encl2 _ (8721/2048) (isub (-1115815931/2500000000) (-4309437879/10000000000) (imul_py (-4386430961/10000000000) (-2193135321/5000000000) pt381.1 hd35.1 (by norm_num)) (imul_nx (-76832763/10000000000) (76832763/10000000000) pt381.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2256029049/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2237195623/2500000000) := sin_encl2 _ (8721/2048) (iadd (-2256029049/2500000000) (-2237195623/2500000000) (imul_py (-8986613569/10000000000) (-8986285119/10000000000) pt381.2 hd35.1 (by norm_num)) (imul_nx (-37502627/10000000000) (37502627/10000000000) pt381.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-372012379/5000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-708472791/10000000000) := imul_px (-372012379/5000000000) (-708472791/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1504317531/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1471182343/10000000000) := imul_px (-1504317531/10000000000) (-1471182343/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-43100052519/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-523107651/125000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (152590829/200000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (1782147117/2000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp239 rp240 h1 h2
  have hx36 : (561437/131072) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (563683/131072) := imul_nn (561437/131072) (563683/131072) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4395/1024) (1123/131072) (by norm_num) hx36
  have hc36 : (-207972257/500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2001429813/5000000000) := cos_encl2 _ (4395/1024) (isub (-207972257/500000000) (-2001429813/5000000000) (imul_py (-2040613641/5000000000) (-1020269371/2500000000) pt382.1 hd36.1 (by norm_num)) (imul_nx (-39108929/5000000000) (39108929/5000000000) pt382.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9164237901/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-454698423/500000000) := sin_encl2 _ (4395/1024) (iadd (-9164237901/10000000000) (-454698423/500000000) (imul_py (-28528971/31250000) (-9128935641/10000000000) pt382.2 hd36.1 (by norm_num)) (imul_nx (-34967181/10000000000) (34967181/10000000000) pt382.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-341802473/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-648724277/10000000000) := imul_px (-341802473/5000000000) (-648724277/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-3765357/25000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1473815889/10000000000) := imul_px (-3765357/25000000) (-1473815889/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-8756731493/2000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42497336357/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (122467973/200000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (464807481/625000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp242 rp243 h1 h2
  have hx37 : (4525837/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4543731/1048576) := imul_nn (4525837/1048576) (4543731/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8857/2048) (8947/1048576) (by norm_num) hx37
  have hc37 : (-120607099/312500000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-3701303403/10000000000) := cos_encl2 _ (8857/2048) (isub (-120607099/312500000) (-3701303403/10000000000) (imul_py (-1890217047/5000000000) (-3780296477/10000000000) pt383.1 hd37.1 (by norm_num)) (imul_nx (-39496537/5000000000) (39496537/5000000000) pt383.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9290135349/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-184505701/200000000) := sin_encl2 _ (8857/2048) (iadd (-9290135349/10000000000) (-184505701/200000000) (imul_py (-9257878703/10000000000) (-144649089/156250000) pt383.2 hd37.1 (by norm_num)) (imul_nx (-16128323/5000000000) (16128323/5000000000) pt383.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-156399967/2500000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-23662569/400000000) := imul_px (-156399967/2500000000) (-23662569/400000000) hp37 hc37 (by norm_num)
  have hi37 : (-1505898983/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-575953/3906250) := imul_px (-1505898983/10000000000) (-575953/3906250) hp37 hs37 (by norm_num)
  have hS37 : (-44409257333/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-21544450291/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (4617499667/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (372655001/625000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp245 rp246 h1 h2
  have hx38 : (4558985/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4577143/1048576) := imul_nn (4558985/1048576) (4577143/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4461/1024) (9079/1048576) (by norm_num) hx38
  have hc38 : (-1782953603/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-850865729/2500000000) := cos_encl2 _ (4461/1024) (isub (-1782953603/5000000000) (-850865729/2500000000) (imul_py (-3484750373/10000000000) (-3484619749/10000000000) pt384.1 hd38.1 (by norm_num)) (imul_nx (-81156833/10000000000) (81156833/10000000000) pt384.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9403353011/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-14948251/16000000) := sin_encl2 _ (4461/1024) (iadd (-9403353011/10000000000) (-14948251/16000000) (imul_py (-1171647577/1250000000) (-937282927/1000000000) pt384.2 hd38.1 (by norm_num)) (imul_nx (-6034479/2000000000) (6034479/2000000000) pt384.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-570305497/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-268322279/5000000000) := imul_px (-570305497/10000000000) (-268322279/5000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1503904503/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1473113149/10000000000) := imul_px (-1503904503/10000000000) (-1473113149/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-4497956283/1000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-2181277257/500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (778398791/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (4489366867/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp248 rp249 h1 h2
  have hx39 : (1147955/262144) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (1152461/262144) := imul_nn (1147955/262144) (1152461/262144) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4493/1024) (2253/262144) (by norm_num) hx39
  have hc39 : (-3271639119/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3108612559/10000000000) := cos_encl2 _ (4493/1024) (isub (-3271639119/10000000000) (-3108612559/10000000000) (imul_py (-3190184751/10000000000) (-3190066927/10000000000) pt385.1 hd39.1 (by norm_num)) (imul_nx (-2545449/312500000) (2545449/312500000) pt385.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-190098061/200000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-590607303/625000000) := sin_encl2 _ (4493/1024) (iadd (-190098061/200000000) (-590607303/625000000) (imul_py (-1895496993/2000000000) (-9477134933/10000000000) pt385.2 hd39.1 (by norm_num)) (imul_nx (-5483617/2000000000) (5483617/2000000000) pt385.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-516438269/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-483730721/10000000000) := imul_px (-516438269/10000000000) (-483730721/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-750189049/5000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-183808623/1250000000) := imul_px (-750189049/5000000000) (-183808623/1250000000) hp39 hs39 (by norm_num)
  have hS39 : (-45496001099/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-44109275861/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (806608533/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (3018897883/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp251 rp252 h1 h2
  have hx40 : (4623467/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4641685/1048576) := imul_nn (4623467/1048576) (4641685/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (1131/256) (9109/1048576) (by norm_num) hx40
  have hc40 : (-1492491491/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-2818609053/10000000000) := cos_encl2 _ (1131/256) (isub (-1492491491/5000000000) (-2818609053/10000000000) (imul_py (-580370153/2000000000) (-290174127/1000000000) pt386.1 hd40.1 (by norm_num)) (imul_nx (-83132217/10000000000) (83132217/10000000000) pt386.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9594913871/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-2386033979/2500000000) := sin_encl2 _ (1131/256) (iadd (-9594913871/10000000000) (-2386033979/2500000000) (imul_py (-9569705437/10000000000) (-191386887/200000000) pt386.2 hd40.1 (by norm_num)) (imul_nx (-12604217/5000000000) (12604217/5000000000) pt386.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-465215627/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-433000447/10000000000) := imul_px (-465215627/10000000000) (-433000447/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1495386707/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-293237909/2000000000) := imul_px (-1495386707/10000000000) (-293237909/2000000000) hp40 hs40 (by norm_num)
  have hS40 : (-22980608363/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-11135569077/2500000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (117830359/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (776354169/5000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp254 rp255 h1 h2
  have hx41 : (2327251/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2336557/524288) := imul_nn (2327251/524288) (2336557/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9109/2048) (4653/524288) (by norm_num) hx41
  have hc41 : (-1350615021/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1264904111/5000000000) := cos_encl2 _ (9109/2048) (isub (-1350615021/5000000000) (-1264904111/5000000000) (imul_py (-653892659/2500000000) (-653866907/2500000000) pt387.1 hd41.1 (by norm_num)) (imul_nx (-42829703/5000000000) (42829703/5000000000) pt387.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2418773263/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-9628287119/10000000000) := sin_encl2 _ (9109/2048) (iadd (-2418773263/2500000000) (-9628287119/10000000000) (imul_py (-9651880141/10000000000) (-965150003/1000000000) pt387.2 hd41.1 (by norm_num)) (imul_nx (-23212911/10000000000) (23212911/10000000000) pt387.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-83157239/2000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-383791559/10000000000) := imul_px (-83157239/2000000000) (-383791559/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1489236407/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-11411609/78125000) := imul_px (-1489236407/10000000000) (-11411609/78125000) hp41 hs41 (by norm_num)
  have hS41 : (-46377002921/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-44926067867/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (-42856439/312500000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (46011193/5000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp257 rp258 h1 h2
  have hx42 : (4684705/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4703327/1048576) := imul_nn (4684705/1048576) (4703327/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (573/128) (9311/1048576) (by norm_num) hx42
  have hc42 : (-484561113/2000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-56250893/250000000) := cos_encl2 _ (573/128) (isub (-484561113/2000000000) (-56250893/250000000) (imul_py (-23364667/100000000) (-467274917/2000000000) pt388.1 hd42.1 (by norm_num)) (imul_nx (-17267773/2000000000) (17267773/2000000000) pt388.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-389758509/400000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4851042663/5000000000) := sin_encl2 _ (573/128) (iadd (-389758509/400000000) (-4851042663/5000000000) (imul_py (-9723215691/10000000000) (-243070809/250000000) pt388.2 hd42.1 (by norm_num)) (imul_nx (-10373517/5000000000) (10373517/5000000000) pt388.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-92107197/2500000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-168598087/5000000000) := imul_px (-92107197/2500000000) (-168598087/5000000000) hp42 hc42 (by norm_num)
  have hi42 : (-296347047/2000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-145397961/1000000000) := imul_px (-296347047/2000000000) (-145397961/1000000000) hp42 hs42 (by norm_num)
  have hS42 : (-46745431709/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-45263264041/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-2853141283/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (-170244653/1250000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp260 rp261 h1 h2
  have hx43 : (2356857/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2366343/524288) := imul_nn (2356857/524288) (2366343/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9225/2048) (4743/524288) (by norm_num) hx43
  have hc43 : (-269186957/1250000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1976379667/10000000000) := cos_encl2 _ (9225/2048) (isub (-269186957/1250000000) (-1976379667/10000000000) (imul_py (-258122489/1250000000) (-2064895411/10000000000) pt389.1 hd43.1 (by norm_num)) (imul_nx (-2766117/312500000) (2766117/312500000) pt389.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9803151199/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2441347227/2500000000) := sin_encl2 _ (9225/2048) (iadd (-9803151199/10000000000) (-2441347227/2500000000) (imul_py (-1956894049/2000000000) (-4892034931/5000000000) pt389.2 hd43.1 (by norm_num)) (imul_nx (-9340477/5000000000) (9340477/5000000000) pt389.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-80903911/2500000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-292667349/10000000000) := imul_px (-80903911/2500000000) (-292667349/10000000000) hp43 hc43 (by norm_num)
  have hi43 : (-736582189/5000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1446083733/10000000000) := imul_px (-736582189/5000000000) (-1446083733/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-47069047353/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-4555593139/1000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-4326305661/10000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (-2808040957/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp263 rp264 h1 h2
  have hx44 : (1185753/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1190439/262144) := imul_nn (1185753/262144) (1190439/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (4641/1024) (2343/262144) (by norm_num) hx44
  have hc44 : (-939912691/5000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-851945171/5000000000) := cos_encl2 _ (4641/1024) (isub (-939912691/5000000000) (-851945171/5000000000) (imul_py (-1791893649/10000000000) (-71672883/400000000) pt390.1 hd44.1 (by norm_num)) (imul_nx (-87931733/10000000000) (87931733/10000000000) pt390.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-394166467/400000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-982173741/1000000000) := sin_encl2 _ (4641/1024) (iadd (-394166467/400000000) (-982173741/1000000000) (imul_py (-9838146023/10000000000) (-4918876531/5000000000) pt390.2 hd44.1 (by norm_num)) (imul_nx (-4003913/2500000000) (4003913/2500000000) pt390.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-279236247/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-15586741/625000000) := imul_px (-279236247/10000000000) (-15586741/625000000) hp44 hc44 (by norm_num)
  have hi44 : (-1463773789/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-718773379/5000000000) := imul_px (-1463773789/10000000000) (-718773379/5000000000) hp44 hs44 (by norm_num)
  have hS44 : (-118370709/25000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-22902659623/5000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-115801589/200000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-849117543/2000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (308011/2097152) := rpow_mid 45 (by norm_num) rp266 rp267 h1 h2
  have hx45 : (4771179/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4789909/1048576) := imul_nn (4771179/1048576) (4789909/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (9337/2048) (9365/1048576) (by norm_num) hx45
  have hc45 : (-1615335359/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-719373119/5000000000) := cos_encl2 _ (9337/2048) (isub (-1615335359/10000000000) (-719373119/5000000000) (imul_py (-1527071251/10000000000) (-763505173/5000000000) pt391.1 hd45.1 (by norm_num)) (imul_nx (-22066027/2500000000) (22066027/2500000000) pt391.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-4948176699/5000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-986868221/1000000000) := sin_encl2 _ (9337/2048) (iadd (-4948176699/5000000000) (-986868221/1000000000) (imul_py (-7720871/7812500) (-1235290091/1250000000) pt391.2 hd45.1 (by norm_num)) (imul_nx (-6819259/5000000000) (6819259/5000000000) pt391.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-47449213/2000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-10409547/500000000) := imul_px (-47449213/2000000000) (-10409547/500000000) hp45 hc45 (by norm_num)
  have hi45 : (-145348821/1000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1428028223/10000000000) := imul_px (-145348821/1000000000) (-1428028223/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-9517105933/2000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-23006755093/5000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-362178383/500000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-2836807969/5000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (609237/4194304) := rpow_mid 46 (by norm_num) rp269 rp270 h1 h2
  have hx46 : (4798727/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4817657/1048576) := imul_nn (4798727/1048576) (4817657/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9391/2048) (9465/1048576) (by norm_num) hx46
  have hc46 : (-1355530243/10000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-36762521/312500000) := cos_encl2 _ (9391/2048) (isub (-1355530243/10000000000) (-36762521/312500000) (imul_py (-632995623/5000000000) (-1265939669/10000000000) pt392.1 hd46.1 (by norm_num)) (imul_nx (-89538997/10000000000) (89538997/10000000000) pt392.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-124137089/125000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1981541599/2000000000) := sin_encl2 _ (9391/2048) (iadd (-124137089/125000000) (-1981541599/2000000000) (imul_py (-1983907923/2000000000) (-19838271/20000000) pt392.2 hd46.1 (by norm_num)) (imul_nx (-2285501/2000000000) (2285501/2000000000) pt392.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-49223851/2500000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-168339317/10000000000) := imul_px (-49223851/2500000000) (-168339317/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-1442506937/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-177220317/1250000000) := imul_px (-1442506937/10000000000) (-177220317/1250000000) hp46 hs46 (by norm_num)
  have hS46 : (-47782425069/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-46181849503/10000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-8686074597/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-3545689237/5000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (593673/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2410681/16777216) := rpow_mid 47 (by norm_num) rp272 rp273 h1 h2
  have hx47 : (2412841/524288) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (2422487/524288) := imul_nn (2412841/524288) (2422487/524288) hT hL47 (by norm_num)
  have hd47 := dtrig _ (2361/512) (4823/524288) (by norm_num) hx47
  have hc47 : (-220082243/2000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-917324411/10000000000) := cos_encl2 _ (2361/512) (isub (-220082243/2000000000) (-917324411/10000000000) (imul_py (-504444579/5000000000) (-252211617/2500000000) pt393.1 hd47.1 (by norm_num)) (imul_nx (-91522057/10000000000) (91522057/10000000000) pt393.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-4979128941/5000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-4969637543/5000000000) := sin_encl2 _ (2361/512) (iadd (-4979128941/5000000000) (-4969637543/5000000000) (imul_py (-4974488483/5000000000) (-4974278001/5000000000) pt393.2 hd47.1 (by norm_num)) (imul_nx (-2320229/2500000000) (2320229/2500000000) pt393.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-3162313/200000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-129840549/10000000000) := imul_px (-3162313/200000000) (-129840549/10000000000) hp47 hc47 (by norm_num)
  have hi47 : (-286176003/2000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-351707891/2500000000) := imul_px (-286176003/2000000000) (-351707891/2500000000) hp47 hs47 (by norm_num)
  have hS47 : (-47940540719/10000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-11577922513/2500000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-2529238653/2500000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-4249105019/5000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2349439/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (1192621/8388608) := rpow_mid 48 (by norm_num) rp275 rp276 h1 h2
  have hx48 : (4851781/1048576) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (4871099/1048576) := imul_nn (4851781/1048576) (4871099/1048576) hT hL48 (by norm_num)
  have hd48 := dtrig _ (9495/2048) (9659/1048576) (by norm_num) hx48
  have hc48 : (-213174377/2500000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-668968443/10000000000) := cos_encl2 _ (9495/2048) (isub (-213174377/2500000000) (-668968443/10000000000) (imul_py (-190212279/2500000000) (-152163367/2000000000) pt394.1 hd48.1 (by norm_num)) (imul_nx (-11481049/1250000000) (11481049/1250000000) pt394.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-4989011007/5000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-4981790897/5000000000) := sin_encl2 _ (9495/2048) (iadd (-4989011007/5000000000) (-4981790897/5000000000) (imul_py (-9971013421/10000000000) (-9970590387/10000000000) pt394.2 hd48.1 (by norm_num)) (imul_nx (-7008593/10000000000) (7008593/10000000000) pt394.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-60614643/5000000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-23420163/2500000000) := imul_px (-60614643/5000000000) (-23420163/2500000000) hp48 hc48 (by norm_num)
  have hi48 : (-709295189/5000000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-174409357/1250000000) := imul_px (-709295189/5000000000) (-174409357/1250000000) hp48 hs48 (by norm_num)
  have hS48 : (-9612354001/2000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-2900335669/625000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-1153554499/1000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-4946742447/5000000000) := SI_step 47 hI47 hi48 (by norm_num)
  have e1 := imul_nx (22840143393/10000000000) (11921571857/5000000000) hM hS48 (by norm_num)
  have e2 := imul_px (-3460663497/2500000000) (-5912903081/5000000000) hT hI48 (by norm_num)
  have e3 := icmul (-181843929/312500000) (-70260489/156250000) (((48:ℕ)):ℝ) (by positivity) hr48 (by norm_num)
  have hPR : (3178483677/10000000000) ≤ PRe 48 σ t ∧ PRe 48 σ t ≤ (470041641/625000000) := iadd (3178483677/10000000000) (470041641/625000000) (iadd (1799497881/2000000000) (751083597/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-28837062003/5000000000) (-55468919669/10000000000) hT hS48 (by norm_num)
  have f2 := imul_nx (1217362399/2500000000) (5722711773/10000000000) hM hI48 (by norm_num)
  have f3 := icmul (-2127885567/312500000) (-523228071/78125000) (((48:ℕ)):ℝ) (by positivity) hi48 (by norm_num)
  have hPI : (3576357309/10000000000) ≤ PIm 48 σ t ∧ PIm 48 σ t ≤ (7753968879/10000000000) := isub (3576357309/10000000000) (7753968879/10000000000) (isub (-63396835779/10000000000) (-12067673853/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3178483677/10000000000)^2 ≤ PRe 48 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3576357309/10000000000)^2 ≤ PIm 48 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 48 σ t (129/256) (65/128) (6/5) (1192621/8388608) (3178483677/10000000000) (3576357309/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp48.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (381/320) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  rcases le_total t (153/128) with g1 | g1
  · 
    rcases le_total σ (129/256) with g2 | g2
    · 
      rcases le_total t (1527/1280) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (129/256) with g4 | g4
    · 
      rcases le_total t (1533/1280) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      exact bx5 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (65/128) → (381/320) ≤ |s.im| → |s.im| ≤ (6/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c78
end EM

#print axioms EM.RB_T120_c78.zeta_ne_zero_rect
